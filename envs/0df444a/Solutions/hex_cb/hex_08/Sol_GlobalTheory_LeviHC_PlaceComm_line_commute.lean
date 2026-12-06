-- Prove2me | solution 1 for GlobalTheory.LeviHC.PlaceComm.line_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:48:01.830488+00:00
-- url     : https://prove2.me/submissions/b0f53145-1661-4756-99ea-3bb1ae272578

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationsCommuteDistinctPlaces
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_25.hex_96.Thm_GlobalTheory_AdelicU_commute_embArch
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.PlaceComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {w w' : InfinitePlace F} {τ : EmbOver E w} {τ' : EmbOver E w'} {Z Z' : Matrix (Fin n) (Fin n) ℂ}
  {γ δ : ℝ → GAd σ J}
namespace GlobalTheory.LeviHC.PlaceComm
theorem _root_.solution (hw : w ≠ w') (hγ : IsLineOf σ J τ Z γ) (hδ : IsLineOf σ J τ' Z' δ) (s t : ℝ) :
    γ s * δ t = δ t * γ s := by
  obtain ⟨y, e, -⟩ := hγ s
  obtain ⟨y', e', -⟩ := hδ t
  rw [e, e']
  exact (commute_embArch σ J y (projArch_embArch_ne σ J hw y')).eq
end GlobalTheory.LeviHC.PlaceComm
