-- Prove2me | Theorems.hex_24.hex_15.Thm_GlobalTheory_T_kaehler_basis_tower_alt
-- name    : GlobalTheory.T.kaehler_basis_tower_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:41.110885+00:00
-- url     : https://prove2.me/theorems/2415bbf6-9b2a-4896-82ef-366e65c8b368
-- title:
--   T: kaehler basis tower alt
-- statement:
--   The T construction uses the kaehler basis tower alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerBasisTowerStatement.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerBasisTowerStatement.lean#L5-L13

import Mathlib
import Definitions.hex_4d.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisTower
import Mathlib
import Definitions.hex_c1.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisTowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kaehler_basis_tower_alt : ∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Algebra.FormallySmooth S T] (e m : ℕ) (z : Fin e → S) (w : Fin m → T),
    LinearIndependent S (fun i => KaehlerDifferential.D R S (z i)) →
    Submodule.span S (Set.range fun i => KaehlerDifferential.D R S (z i)) = ⊤ →
    LinearIndependent T (fun i => KaehlerDifferential.D S T (w i)) →
    Submodule.span T (Set.range fun i => KaehlerDifferential.D S T (w i)) = ⊤ →
    LinearIndependent T (fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) ∧
    Submodule.span T (Set.range fun i => KaehlerDifferential.D R T (Fin.append (fun i => algebraMap S T (z i)) w i)) = ⊤ := by sorry
