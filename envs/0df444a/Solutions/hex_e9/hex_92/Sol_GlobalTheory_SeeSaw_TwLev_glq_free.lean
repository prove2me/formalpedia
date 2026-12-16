-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TwLev.glq_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:15:21.438624+00:00
-- url     : https://prove2.me/submissions/7ae29c31-4688-4f57-b73f-060f06a33ad9

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3e.hex_0e.Thm_GlobalTheory_Mem_ColAd_Near_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.SeeSaw.TwLev
theorem _root_.solution {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))} {p : DecoF E n ST SG Q} {a b : GLG E n SG} {c d : GLQ E n Q}
    (h : ((1, a, c) : UF E n × GLG E n SG × GLQ E n Q) • p = ((1, b, d) : UF E n × GLG E n SG × GLQ E n Q) • p) : c = d := by
  funext P
  have e := congrArg (fun q : DecoF E n ST SG Q => q.fr P) h
  change (1 : UF E n).1 * p.1.2 P * ((c P)⁻¹).1 = (1 : UF E n).1 * p.1.2 P * ((d P)⁻¹).1 at e
  exact inv_injective (Subtype.ext (mul_left_cancel e))
end GlobalTheory.SeeSaw.TwLev
