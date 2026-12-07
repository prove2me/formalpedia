-- Prove2me | Theorems.hex_05.hex_e2.Thm_Kyprianou_Ch10_Draft_result_10_8_v3_bounded_supremum
-- name    : Kyprianou.Ch10.Draft.result_10_8_v3_bounded_supremum
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T13:31:46.105836+00:00
-- url     : https://prove2.me/theorems/05e237bf-a4c3-570d-8cfa-c264028c0611
-- title:
--   The residual bounded-supremum reading of Corollary 10.8
-- statement:
--   The residual reading of Corollary 10.8: the bounded supremum event instead of the extinction event. Under killing = 0 the two events coincide almost surely, because the population path is non-decreasing and never eventually constant, so a bounded path must have hit zero; that dichotomy has no Proved card in the Chapter 10 or Chapter 8 corpus. The Proved content is carried by Kyprianou.Ch10.Draft.result_10_8_v3. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10; round nineteen third revision of the Corollary 10.8 obligation and second revision of the reverse coupled construction

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability MechanismGrows GreyAtInfinity populationSup)

/-- The residual reading of Corollary 10.8: the bounded supremum event rather than the
    extinction event. Under killing = 0 the two coincide, because the population path is
    non-decreasing and never eventually constant, so a bounded path must have hit zero;
    that dichotomy has no Proved card in the corpus. -/

theorem Kyprianou.Ch10.Draft.result_10_8_v3_bounded_supremum :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T)) := by
  sorry
