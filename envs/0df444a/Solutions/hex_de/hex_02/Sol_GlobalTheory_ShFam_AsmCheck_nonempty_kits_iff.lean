-- Prove2me | solution 1 for GlobalTheory.ShFam.AsmCheck.nonempty_kits_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:12:19.03073+00:00
-- url     : https://prove2.me/submissions/1474b2c9-29e3-40f0-99f3-c04488c7d2b8

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Theorems.hex_22.hex_59.Thm_GlobalTheory_ShFam_AsmCheck_exists_kit
import Theorems.hex_e0.hex_04.Thm_GlobalTheory_ShFam_AsmCheck_nonempty_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
namespace GlobalTheory.ShFam.AsmCheck
theorem _root_.solution (F : SrcFam A) (L : CmList A) (C : CxSt D.what₂.LL)
    (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) :
    Nonempty (Kits F L C jC ngJunk) ↔ ∀ N j hN hj (κ : Lv A), Nonempty (F.src N j hN hj κ).Flag :=
  ⟨fun ⟨k⟩ N j hN hj κ => ⟨(k N j hN hj κ).Φ⟩, fun H => ⟨fun N j hN hj κ =>
    (exists_kit _ L C jC ngJunk (H N j hN hj κ).some (nonempty_key _).some (padAny N j hj _ jC)).choose⟩⟩
end GlobalTheory.ShFam.AsmCheck
