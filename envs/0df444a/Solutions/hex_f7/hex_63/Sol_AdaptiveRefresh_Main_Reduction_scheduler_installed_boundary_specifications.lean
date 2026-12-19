-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_installed_boundary_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:10:28.935479+00:00
-- url     : https://prove2.me/submissions/2a85c81a-708b-4387-a624-c9145c82cde6

import Definitions.hex_9d.hex_c4.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledBoundaries
import Theorems.hex_dd.hex_3d.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_initial_phase
import Theorems.hex_51.hex_9d.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_update_phase

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

private theorem bernstein59_installed_boundaries : Bernstein59InstalledBoundaries := by
  intro h c decomposer C K hc hC hK kappa exponent d confidence
  intro samplingK samplingPositive sizeRate nativeRate sizePositive nativePositive rates
  intro child entry regs targets coord loc rate B n m T ε G S hn dense ep small valid cap weight unit horizon measurable
  intro slots root φ η A program full clean sourceGood childGood
  intro pieceEntry strength samplerBounds maxBirth limit bits floor rootStrategy authority rootRate birthRate eraseRate carry
  exact ⟨scheduler_installed_initial_phase h c decomposer C K hc hC hK samplingK samplingPositive sizeRate nativeRate
      sizePositive nativePositive rates n m T ε G S hn dense ep small valid cap weight unit horizon measurable full clean
      sourceGood childGood,
    scheduler_installed_update_phase h c decomposer C K hc hC hK samplingK samplingPositive sizeRate nativeRate
      sizePositive nativePositive rates n m T ε G S hn dense ep small valid cap weight unit horizon measurable full clean
      sourceGood childGood⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



theorem solution :
  (Bernstein59InstalledBoundaries) :=
  bernstein59_installed_boundaries

#print axioms solution
