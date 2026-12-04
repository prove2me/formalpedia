-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.isRep_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:37:01.186517+00:00
-- url     : https://prove2.me/submissions/782ff62e-5047-4f4d-b6c6-10411c59be9f

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Theorems.hex_8c.hex_f2.Thm_Formalism_L2_DIV_CoF_val_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_15.hex_89.Thm_GlobalTheory_CompanionTheory_KerUniq_val_mem
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)] {μ : Measure (G n)}
namespace GlobalTheory.CompanionTheory.WaveCp.Rep
theorem _root_.solution {Y : ℕ → Lp V 2 μ} {Y' : Lp V 2 μ} {h : ℕ → Mat n → V} {h' : Mat n → V}
    (hY : Filter.Tendsto Y Filter.atTop (nhds Y')) (hr : ∀ j, IsRep μ (h j) (Y j))
    (hp : ∀ x ∈ GLs n, Filter.Tendsto (fun j => h j x) Filter.atTop (nhds (h' x))) : IsRep μ h' Y' := by
  have hm : TendstoInMeasure μ (fun j => (Y j : G n → V)) Filter.atTop (Y' : G n → V) :=
    tendstoInMeasure_of_tendsto_Lp hY
  obtain ⟨ns, hmono, hns⟩ := hm.exists_seq_tendsto_ae
  have hall : ∀ᵐ g ∂μ, ∀ j, (Y j : G n → V) g = h j g.val := ae_all_iff.2 hr
  unfold IsRep
  filter_upwards [hns, hall] with g h1 h2
  have h3 := (hp g.val (GlobalTheory.CompanionTheory.KerUniq.val_mem g)).comp hmono.tendsto_atTop
  refine tendsto_nhds_unique h1 (h3.congr fun j => (h2 (ns j)).symm)
end GlobalTheory.CompanionTheory.WaveCp.Rep
