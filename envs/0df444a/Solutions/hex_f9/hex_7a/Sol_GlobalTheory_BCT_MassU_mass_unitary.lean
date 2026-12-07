-- Prove2me | solution 1 for GlobalTheory.BCT.MassU.mass_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:57.353067+00:00
-- url     : https://prove2.me/submissions/2905be85-b326-4521-aba0-133972643514

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_57.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_TwistedGLMassFormulaStatement
import Definitions.hex_9a.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormula
import Theorems.hex_85.hex_26.Thm_GlobalTheory_BCT_MassU_exists_norm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_CuspRep_NormTriv_exists_norm
import Theorems.hex_fd.hex_fa.Thm_GlobalTheory_LFun_InertChart_exists_norm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_d4.Thm_GlobalTheory_SplitOffPlaces_exists_norm
import Theorems.hex_4f.hex_c5.Thm_GlobalTheory_T_twisted_GL_mass_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.MassU
namespace GlobalTheory.BCT.MassU
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ γ : UE E n, γ.1.val.charpoly ∈ Ell E n → mass (MonoidHom.id _) (ratFinU E n) (finPt γ) = kap γ.1.val.charpoly * 2 ^ nfac γ.1.val.charpoly := by
  intro E _ _ _ hE n _ γ hγ
  obtain ⟨δ, hδ, hm⟩ := exists_norm γ
  rw [hm, ← hδ]
  exact GlobalTheory.T.twisted_GL_mass_formula E hE n δ (hδ ▸ hγ)
end GlobalTheory.BCT.MassU
