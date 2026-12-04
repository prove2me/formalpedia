-- Prove2me | solution 1 for GlobalTheory.SplitExtComm.isCommMonObj_of_isGt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:35:37.035479+00:00
-- url     : https://prove2.me/submissions/785155e2-e11a-473a-82a6-cfb507dfc4f8

import Mathlib
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuasiCompactIffLocallyOfFinitePresentation
import Definitions.hex_2b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GrpObjOfDenseOpen
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsCommMonObjOfDominant
import Theorems.hex_d0.hex_73.Thm_GlobalTheory_SplitExtComm_isCommMonObj_of_dominant
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_GtBaseChange_isGt_extBC
import Theorems.hex_a0.hex_5d.Thm_GlobalTheory_SemiAbelianCompare_isCommMonObj_of_torusExtension
import Theorems.hex_fd.hex_8f.Thm_GlobalTheory_UnitRigidity_smooth_geometricallyConnected_of_isGt
import Theorems.hex_eb.hex_84.Thm_GlobalTheory_nonempty_torusExtension_of_isGt
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SplitExtComm
namespace GlobalTheory.SplitExtComm
theorem _root_.solution {O C : Type} [CommRing O] [Field C] [Algebra O C]
    (hinj : Function.Injective (algebraMap O C)) (E : SplitExt (Spec (CommRingCat.of O)))
    (G : Over (Spec (CommRingCat.of O))) [GrpObj G] (h : E.IsGt G) : IsCommMonObj G := by
  obtain ⟨hs, -⟩ := UnitRigidity.smooth_geometricallyConnected_of_isGt E G h
  obtain ⟨d⟩ := h
  have := d.q_affine
  have := E.isAbelian.proper
  have : IsSeparated G.hom := by
    rw [← Over.w d.q]
    infer_instance
  let f : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom (algebraMap O C))
  have : IsSchemeTheoreticallyDominant f :=
    ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective _ hinj
  obtain ⟨T⟩ := nonempty_torusExtension_of_isGt _ _ (GtBaseChange.isGt_extBC f E G d)
  have := SemiAbelianCompare.isCommMonObj_of_torusExtension T
  exact isCommMonObj_of_dominant (isGrpPullback_pullback G f)
end GlobalTheory.SplitExtComm
