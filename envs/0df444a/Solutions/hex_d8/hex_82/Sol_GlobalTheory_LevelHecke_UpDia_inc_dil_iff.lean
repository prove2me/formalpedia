-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpDia.inc_dil_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:46.252609+00:00
-- url     : https://prove2.me/submissions/703b8041-ed42-4103-b7e9-05c550ad0c0a

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpecStatement
import Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamond
import Theorems.hex_35.hex_98.Thm_GlobalTheory_LevelHecke_UpDia_inc_dil
import Theorems.hex_b0.hex_ba.Thm_GlobalTheory_LevelHecke_Pr_dil_dil
import Theorems.hex_aa.hex_e8.Thm_GlobalTheory_LevelHecke_Pr_dil_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.UpDia
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
namespace GlobalTheory.LevelHecke.UpDia
theorem _root_.solution {res : R →+* k} (hs : Function.Surjective res) {t : R} {p : Pr R V k} (hp : p.Ok res)
    (q : Pr R V k) {a : k} (ha : a ≠ 0) : Pr.Inc res t (p.dil a) (q.dil a) ↔ Pr.Inc res t p q := by
  refine ⟨fun h => ?_, fun h => inc_dil hs hp h ha⟩
  have := inc_dil hs (hp.dil ha) h (inv_ne_zero ha)
  rwa [Pr.dil_dil, Pr.dil_dil, inv_mul_cancel₀ ha, Pr.dil_one, Pr.dil_one] at this
end GlobalTheory.LevelHecke.UpDia
