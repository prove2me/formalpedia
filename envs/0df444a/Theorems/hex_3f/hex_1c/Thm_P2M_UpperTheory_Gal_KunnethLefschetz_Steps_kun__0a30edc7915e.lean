-- Prove2me | Theorems.hex_3f.hex_1c.Thm_P2M_UpperTheory_Gal_KunnethLefschetz_Steps_kun__0a30edc7915e
-- name    : P2M_UpperTheory_Gal_KunnethLefschetz_Steps_kun__0a30edc7915e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:45.306575+00:00
-- url     : https://prove2.me/theorems/3f1c709f-919f-562c-afb1-d9d445ef0c7a
-- title:
--   P2 M Upper Theory Gal Kunneth Lefschetz Steps kun  0a30edc7915e: P2 M Upper Theory Gal Kunneth Lefschetz Steps kun  0a30edc7915e
-- statement:
--   The P2 M Upper Theory Gal Kunneth Lefschetz Steps kun  0a30edc7915e construction uses the P2 M Upper Theory Gal Kunneth Lefschetz Steps kun  0a30edc7915e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/IntOne.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/IntOne.lean#L58-L59

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_IntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
open UpperTheory.Gal.KunnethLefschetz.Steps
variable (H : Steps) (hI : In) (hT : TrIn) (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] (hl : (l : k) ≠ 0)
include H hI hl

theorem P2M_UpperTheory_Gal_KunnethLefschetz_Steps_kun__0a30edc7915e (d : ℕ) {X : Scheme.{0}} (p : X ⟶ S k) (hp : SP d p) : Kun l k d p := by sorry

alias «UpperTheory».«Gal».«KunnethLefschetz».«Steps».«kun'» := P2M_UpperTheory_Gal_KunnethLefschetz_Steps_kun__0a30edc7915e
