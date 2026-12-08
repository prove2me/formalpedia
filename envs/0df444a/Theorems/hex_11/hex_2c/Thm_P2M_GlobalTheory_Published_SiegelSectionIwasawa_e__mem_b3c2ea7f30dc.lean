-- Prove2me | Theorems.hex_11.hex_2c.Thm_P2M_GlobalTheory_Published_SiegelSectionIwasawa_e__mem_b3c2ea7f30dc
-- name    : P2M_GlobalTheory_Published_SiegelSectionIwasawa_e__mem_b3c2ea7f30dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:43:45.119876+00:00
-- url     : https://prove2.me/theorems/112ca4f3-046f-568b-b86f-7862fdf3f563
-- title:
--   P2 M Global Theory Published Siegel Section Iwasawa e  mem b3c2ea7f30dc: P2 M Global Theory Published Siegel Section Iwasawa e  mem b3c2ea7f30dc
-- statement:
--   The P2 M Global Theory Published Siegel Section Iwasawa e  mem b3c2ea7f30dc construction uses the P2 M Global Theory Published Siegel Section Iwasawa e  mem b3c2ea7f30dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelSectionLeviMulEqAbsDetPow.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelSectionLeviMulEqAbsDetPow.lean#L206-L209

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
variable {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
variable {L₀ : Submodule (𝓞 D.host.E) (Fin V₀.rank → D.host.E)}

theorem P2M_GlobalTheory_Published_SiegelSectionIwasawa_e__mem_b3c2ea7f30dc {x : Fin r → D.host.E} (h : x ∈ stdLattice D.host.E r) : d.e' *ᵥ x ∈ lat d L₀ := by sorry

alias «GlobalTheory».«Published».«SiegelSectionIwasawa».«e'_mem» := P2M_GlobalTheory_Published_SiegelSectionIwasawa_e__mem_b3c2ea7f30dc
