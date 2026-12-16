-- Prove2me | solution 1 for GlobalTheory.T.keyDatum_false_of_modelSection_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:59:52.034765+00:00
-- url     : https://prove2.me/submissions/720aca73-29d2-4bd0-bfad-f29a0aea6c87

import Mathlib
import Definitions.hex_ac.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFalseOfModelSectionZero
import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFibreOfComposableBaseChangeStatement
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFalseOfModelSectionZeroStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f3.hex_ba.Thm_GlobalTheory_KeyEven_not_keyOn_of_sec_zero
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (G : Over (Sp K)) [GrpObj G] [IsCommMonObj G] (L : RigLB G) (σ : L.L.Sec) (x : KeyIn K) (y : Fin x.P.g → (epsR K ⟶ G)), KeyOn (RingHom.id K) x G L σ y → (∀ i, σ.f i = 0) → False := by
  first | exact @GlobalTheory.KeyEven.not_keyOn_of_sec_zero | exact GlobalTheory.KeyEven.not_keyOn_of_sec_zero | (intros; apply GlobalTheory.KeyEven.not_keyOn_of_sec_zero <;> assumption)
end _root_.GlobalTheory.T
