-- Prove2me | Theorems.hex_2d.hex_89.Thm_UpperTheory_firstChernClass_projBundle_line_of_twist_equiv
-- name    : UpperTheory.firstChernClass_projBundle_line_of_twist_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:45:59.364805+00:00
-- url     : https://prove2.me/theorems/2d898ef9-7742-5833-90e5-b7001ecf2497
-- title:
--   Upper Theory: first Chern Class proj Bundle line of twist equiv
-- statement:
--   The Upper Theory construction uses the first Chern Class proj Bundle line of twist equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FirstChernClassProjBundleLineOfTwistEquiv.lean#L38-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FirstChernClassProjBundleLineOfTwistEquiv.lean#L38-L95

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_3f.hex_86.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassEqZsmulOfLineUnitEqZpow
import Definitions.hex_f0.hex_09.Def_Development_AutomorphicArithmetic_WhittakerHecke_ChernPowerZsmulEqPowSmul
import Definitions.hex_5d.hex_89.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassProjBundleLineOfTwistEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.firstChernClass_projBundle_line_of_twist_equiv :
    In → ∀ (q : ℕ) [NeZero q] {T W : Scheme.{0}} (r : T ⟶ W) (d : ℕ) {Ec Ee : Spc} (ac : Ec ⟶ sch.obj W) (ae : Ee ⟶ sch.obj T)
        (V : Ec ⟶ ofCat (glCat d)) (F : Ee ⟶ pullback V (PGL.pr d)),
        (∀ i : ℤ, Eqv _ ac (tw q i)) → (∀ i : ℤ, Eqv _ ae (tw q i)) → (∀ i : ℤ, Eqv _ F (tw q i)) →
        F ≫ pullback.fst V (PGL.pr d) ≫ ac = ae ≫ sch.map r → IsUnit (q : Γ(W, ⊤)) →
        ∀ (L : Ee ⟶ ofCat (glCat 1)) (ε : ℤˣ),
        (∀ (U : Scheme.{0}) (y : Sx Ee 1 U), lineUnit L y = lineUnit (F ≫ pullback.snd V (PGL.pr d) ≫ PGL.line d) y ^ (ε : ℤ)) →
        ∀ x : Ht q (sch.obj T) 2 1, pull _ ae _ 2 x = c1 q L → PBT q d r x := by sorry
