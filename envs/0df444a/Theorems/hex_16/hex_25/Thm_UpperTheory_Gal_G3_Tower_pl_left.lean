-- Prove2me | Theorems.hex_16.hex_25.Thm_UpperTheory_Gal_G3_Tower_pl_left
-- name    : UpperTheory.Gal.G3.Tower.pl_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:29:17.949287+00:00
-- url     : https://prove2.me/theorems/1625a948-029e-5b09-b40c-906322874465
-- title:
--   Tower: pl left
-- statement:
--   The Tower construction uses the pl left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/IsAdmissibleIntegralBasisChangeOne.lean#L48-L50

import Definitions.hex_77.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_BcMapFst
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsWtZero
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct
universe u v
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3
open UpperTheory.Gal.G3.Tower
variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R] (T : Th.{u} B R)

theorem UpperTheory.Gal.G3.Tower.pl_left {i j : X.ι} {h k : G} (a : X.admitted i j h) (hk : k ∈ X.K j) (x : T.H (X.q j)) :
    X.pl T i j (k * h) x = X.pl T i j h x := by sorry
