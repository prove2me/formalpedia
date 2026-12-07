-- Prove2me | solution 1 for GlobalTheory.PlaneIdeal.count_nonneg_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:58.834685+00:00
-- url     : https://prove2.me/submissions/bc794e5d-167a-4afc-bac1-15f465e323b3

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_68.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsExactIdeal
import Definitions.hex_28.hex_99.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HCFFromRecipA
import Definitions.hex_0c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeLt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_29.hex_c4.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_exists_exact
import Theorems.hex_cb.hex_b7.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_count_spanSingleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneIdeal
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaneIdeal
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (w : HeightOneSpectrum (𝓞 E))
    (h : ∀ s ∈ I, w.valuation E s ≤ 1) : 0 ≤ FractionalIdeal.count E w I := by
  obtain ⟨y, hy, hy0, he⟩ := PI.UnitaryGroupMassFormula.CntFormula.R6.exists_exact w hI
  rw [← he, ReciprocityTheory.Neutral.Bridge.HCFR.count_spanSingleton E w hy0]
  have h1 := h y hy
  have h0 : w.valuation E y ≠ 0 := (map_ne_zero _).2 hy0
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega
end GlobalTheory.PlaneIdeal
