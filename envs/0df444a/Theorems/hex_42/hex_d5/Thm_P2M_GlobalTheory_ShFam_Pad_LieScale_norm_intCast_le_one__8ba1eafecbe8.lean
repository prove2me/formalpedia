-- Prove2me | Theorems.hex_42.hex_d5.Thm_P2M_GlobalTheory_ShFam_Pad_LieScale_norm_intCast_le_one__8ba1eafecbe8
-- name    : P2M_GlobalTheory_ShFam_Pad_LieScale_norm_intCast_le_one__8ba1eafecbe8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:02:42.676896+00:00
-- url     : https://prove2.me/theorems/42d53f84-4a2a-5f60-bf4b-ea6da801159d
-- title:
--   P2 M Global Theory Sh Fam Pad Lie Scale norm int Cast le one  8ba1eafecbe8: P2 M Global Theory Sh Fam Pad Lie Scale norm int Cast le one  8ba1eafecbe8
-- statement:
--   The P2 M Global Theory Sh Fam Pad Lie Scale norm int Cast le one  8ba1eafecbe8 construction uses the P2 M Global Theory Sh Fam Pad Lie Scale norm int Cast le one  8ba1eafecbe8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSlopeBoundsFrames.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSlopeBoundsFrames.lean#L40-L43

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

theorem P2M_GlobalTheory_ShFam_Pad_LieScale_norm_intCast_le_one__8ba1eafecbe8 (n : ℤ) : ‖(n : C)‖ ≤ 1 := by sorry

alias «GlobalTheory».«ShFam».«Pad».«LieScale».«norm_intCast_le_one'» := P2M_GlobalTheory_ShFam_Pad_LieScale_norm_intCast_le_one__8ba1eafecbe8
