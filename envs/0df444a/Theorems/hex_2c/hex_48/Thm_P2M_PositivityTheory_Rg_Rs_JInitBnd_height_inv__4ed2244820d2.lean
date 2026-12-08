-- Prove2me | Theorems.hex_2c.hex_48.Thm_P2M_PositivityTheory_Rg_Rs_JInitBnd_height_inv__4ed2244820d2
-- name    : P2M_PositivityTheory_Rg_Rs_JInitBnd_height_inv__4ed2244820d2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:04:56.287487+00:00
-- url     : https://prove2.me/theorems/2c489b58-006d-591d-920f-56600c4caa4c
-- title:
--   P2 M Positivity Theory Rg Rs JInit Bnd height inv  4ed2244820d2: P2 M Positivity Theory Rg Rs JInit Bnd height inv  4ed2244820d2
-- statement:
--   The P2 M Positivity Theory Rg Rs JInit Bnd height inv  4ed2244820d2 construction uses the P2 M Positivity Theory Rg Rs JInit Bnd height inv  4ed2244820d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L105-L106

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JInitBnd
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]
omit [IsTotallyComplex E]

theorem P2M_PositivityTheory_Rg_Rs_JInitBnd_height_inv__4ed2244820d2 (y : GL (Fin n) (Cinf E)) : GlobalTheory.CuspRep.height y⁻¹ = GlobalTheory.CuspRep.height y := by sorry

alias «PositivityTheory».«Rg».«Rs».«JInitBnd».«height_inv'» := P2M_PositivityTheory_Rg_Rs_JInitBnd_height_inv__4ed2244820d2
