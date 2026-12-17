-- Prove2me | solution 1 for GlobalTheory.ShFam.AsmCheck.kL_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:41.017321+00:00
-- url     : https://prove2.me/submissions/acc5309f-3007-4ca0-a92b-ffce31ba3b4d

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Theorems.hex_fe.hex_b7.Thm_GlobalTheory_ShFam_AsmCheck_embedding_compat_heq
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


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
variable {T : Top D} {h : LawsP T} {F : SrcFam (ambOf T.Q h.pins.1)}
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL} {K : CutSt C} {R : ResSt C}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {k : Kits F L C jC ng}
namespace GlobalTheory.ShFam.AsmCheck
theorem _root_.solution {P : FormsOver K R k} (hP : P.toWeightFamilies = recB h.toLawsCore) (x : P.KO) (x' : T.Q.c.F)
    (hx : HEq x x') : D.what₂.embLL (P.kL x) = (x' : ℂ) :=
  embedding_compat_heq hP P.kL P.kL_eO T.Q.c.F.val.toRingHom h.pins.2.2.1 x x' hx
end GlobalTheory.ShFam.AsmCheck
