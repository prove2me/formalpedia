-- Prove2me | solution 1 for GlobalTheory.PrismS.letEmb_QQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:25:53.167948+00:00
-- url     : https://prove2.me/submissions/be570893-4567-4ce8-bd2c-0673261ed125

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOneStatement
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasisStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinfStatement
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegers
import Theorems.hex_a3.hex_a3.Thm_P2M_GlobalTheory_PrismS_let__pow_const_af43cb0f9e32
import Theorems.hex_28.hex_b3.Thm_GlobalTheory_PrismS_phi_pow_q
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_c0.hex_ec.Thm_GlobalTheory_PrismS_map_QQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.Cyc PowerSeries
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS
variable {l : ℕ} [hl : Fact l.Prime]
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL}
namespace GlobalTheory.PrismS
theorem _root_.solution (R : WSer Γ) (h : R.φ₀ = phi l ↥(OL LL)) : letEmb Γ.emb (QQ l (WK K) s) = R.Q := by
  obtain ⟨_, _, l0, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have h1 := phi_pow_q l0 Γ.s_pos R.q₀ (h ▸ R.φ₀_X)
  rw [← h] at h1
  have h2 : letEmb Γ.emb (QQ l (WK K) s) = fun _ => (R.φ₀ ^ (s - 1)) R.q₀ :=
    funext fun i => (map_QQ (embW (Γ.emb i)).toRingHom s).trans h1
  exact h2.trans (letφ_pow_const R.φ₀ (s - 1) R.q₀).symm
end GlobalTheory.PrismS
