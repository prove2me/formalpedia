-- Prove2me | Theorems.hex_39.hex_72.Thm_P2M_GlobalTheory_ShFam_Pad_LieScale_norm_natCast_le_one__492112655c97
-- name    : P2M_GlobalTheory_ShFam_Pad_LieScale_norm_natCast_le_one__492112655c97
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:52.451409+00:00
-- url     : https://prove2.me/theorems/3972fdc4-92c0-59be-b76b-8165f41bf754
-- title:
--   P2 M Global Theory Sh Fam Pad Lie Scale norm nat Cast le one  492112655c97: P2 M Global Theory Sh Fam Pad Lie Scale norm nat Cast le one  492112655c97
-- statement:
--   The P2 M Global Theory Sh Fam Pad Lie Scale norm nat Cast le one  492112655c97 construction uses the P2 M Global Theory Sh Fam Pad Lie Scale norm nat Cast le one  492112655c97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSlopeBoundsFrames.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSlopeBoundsFrames.lean#L33-L38

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_b7.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeB
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieScale
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]

theorem P2M_GlobalTheory_ShFam_Pad_LieScale_norm_natCast_le_one__492112655c97 (n : ℕ) : ‖(n : C)‖ ≤ 1 := by sorry

alias «GlobalTheory».«ShFam».«Pad».«LieScale».«norm_natCast_le_one'» := P2M_GlobalTheory_ShFam_Pad_LieScale_norm_natCast_le_one__492112655c97
