-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_replay_entry_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-17T01:14:47.095988+00:00
-- url     : https://prove2.me/submissions/e107a82c-d9c2-47f3-81b5-6b225d6952aa

import Theorems.hex_d4.hex_93.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_initial_prefix_specifications
import Theorems.hex_87.hex_13.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_initial_handler_specifications

open AdaptiveRefresh.Main.Reduction

private abbrev propositionOf {P : Prop} (_ : P) : Prop := P

set_option linter.defProp false in
private def initialWitness :=
  And.intro (@scheduler_dense_initial_prefix_specifications.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.2.2.1)
    (And.intro (@scheduler_dense_initial_prefix_specifications.2.2.2.2.2.2.2.2.2.2.2.2)
    (And.intro (@scheduler_dense_initial_handler_specifications.1)
    (And.intro (@scheduler_dense_initial_handler_specifications.2.1)
    (@scheduler_dense_initial_handler_specifications.2.2)))))))))))))))

theorem solution : propositionOf initialWitness := initialWitness

#print axioms solution
