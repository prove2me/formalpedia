-- Prove2me | Theorems.hex_15.hex_e5.Thm_UpperTheory_projBundleData_bundle_isLocallySurjective_etale
-- name    : UpperTheory.projBundleData_bundle_isLocallySurjective_etale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:29.098021+00:00
-- url     : https://prove2.me/theorems/15e538e9-f26c-5639-b0a5-5db29c92f3be
-- title:
--   Upper Theory: proj Bundle Data bundle is Locally Surjective etale
-- statement:
--   The Upper Theory construction uses the proj Bundle Data bundle is Locally Surjective etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataBundleIsLocallySurjectiveEtale.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ProjBundleDataBundleIsLocallySurjectiveEtale.lean#L21-L38

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_a4.hex_40.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataBundleIsLocallySurjectiveEtale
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

theorem UpperTheory.projBundleData_bundle_isLocallySurjective_etale :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d),
        Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} ((P.bunF ≫ P.pS).app (op ⦋0⦌)) := by sorry
