-- Prove2me | Theorems.hex_17.hex_2c.Thm_Formalism_IndefR_Eqv_Act_level_action_independent_of_primes
-- name    : Formalism.IndefR.Eqv.Act.level_action_independent_of_primes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:02.138999+00:00
-- url     : https://prove2.me/theorems/172c97fd-36ed-5168-85db-169d8cda27a8
-- title:
--   Act: level action independent of primes
-- statement:
--   The Act construction uses the level action independent of primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MemBlockTriangularTwoBlockSizesOfLe.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MemBlockTriangularTwoBlockSizesOfLe.lean#L85-L95

import Definitions.hex_14.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PrincipalLevelAction
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
variable {n r : ℕ} {κF : Type} [CommRing κF]

theorem Formalism.IndefR.Eqv.Act.level_action_independent_of_primes (hn : V.rank ≤ r) (hr : r ≤ V.rank) (t j : ℕ) (Pg Q : Finset (Pl D.host.E))
    (P : LevelP Pg r ℂ) (χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (ξ ξ' : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (fr : Formalism.IndefR.Lev.Frm)
    (g0 : G0 Pg r) :
    actG0 V β (datY V.rank r t j hr Pg Q P χ ξ fr) g0 = actG0 V β (datY V.rank r t j hr Pg ∅ P χ ξ' fr) g0 := by sorry
