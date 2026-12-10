-- Prove2me | Theorems.hex_10.hex_e8.Thm_P2M_GlobalTheory_PtExt_ChernContr_snd_epsHom__4fbf1619ea85
-- name    : P2M_GlobalTheory_PtExt_ChernContr_snd_epsHom__4fbf1619ea85
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:39:18.885019+00:00
-- url     : https://prove2.me/theorems/10e8ac89-63f0-58f9-895c-93532797f877
-- title:
--   P2 M Global Theory Pt Ext Chern Contr snd eps Hom  4fbf1619ea85: P2 M Global Theory Pt Ext Chern Contr snd eps Hom  4fbf1619ea85
-- statement:
--   The P2 M Global Theory Pt Ext Chern Contr snd eps Hom  4fbf1619ea85 construction uses the P2 M Global Theory Pt Ext Chern Contr snd eps Hom  4fbf1619ea85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCocycleTangentContractionCohomologousTorsor.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernCocycleTangentContractionCohomologousTorsor.lean#L47-L49

import Mathlib
import Definitions.hex_b5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocCocOf
import Definitions.hex_e8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProduct
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PreimageEqTopOfSurjective
import Definitions.hex_47.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCocycleTangentContractionCohomologousTorsor
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.ChernContr
variable {R : Type} [CommRing R] {D D' : Type} [CommRing D] [CommRing D']

theorem P2M_GlobalTheory_PtExt_ChernContr_snd_epsHom__4fbf1619ea85 [Algebra R D] [Algebra R D'] (φ : D →ₐ[R] D') (z : DualNumber D) :
    (epsHom φ z).snd = φ z.snd := by sorry

alias «GlobalTheory».«PtExt».«ChernContr».«snd_epsHom'» := P2M_GlobalTheory_PtExt_ChernContr_snd_epsHom__4fbf1619ea85
