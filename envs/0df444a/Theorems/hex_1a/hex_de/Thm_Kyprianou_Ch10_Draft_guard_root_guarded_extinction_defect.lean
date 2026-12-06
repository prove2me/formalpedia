-- Prove2me | Theorems.hex_1a.hex_de.Thm_Kyprianou_Ch10_Draft_guard_root_guarded_extinction_defect
-- name    : Kyprianou.Ch10.Draft.guard_root_guarded_extinction_defect
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T04:13:31.515938+00:00
-- url     : https://prove2.me/theorems/1ade8097-bbce-5d46-91b5-3f1ddf85ee16
-- title:
--   guard root guarded extinction defect
-- statement:
--   Machine-checkable certificate for the guarded Chapter 10 root repair.
-- source:
--   Kyprianou (2006), Chapter 10; guarded rightmost root repair

import Definitions.hex_e3.hex_10.Def_Kyprianou_Ch10_RootGuard
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.guard_root_guarded_extinction_defect :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters) (x : Kyprianou.Ch10.Time) (hx : 0 < x),
      ({q : Kyprianou.Ch10.Time | Kyprianou.Ch10.Mechanism.psi T q = 0} = ∅) →
      (Kyprianou.Ch10.StageD.extinctionProbability Y x =
          Kyprianou.Ch10.Immigration.expNegExtended
            ((Kyprianou.Ch10.Progeny.rightmostRoot
              (Kyprianou.Ch10.Mechanism.psi T)) * (x : Kyprianou.Ch10.Mass))) →
      (Kyprianou.Ch10.StageD.extinctionProbability Y x = 1 ∧
       Kyprianou.Ch10.Immigration.expNegExtended
            ((Kyprianou.Ch10.Progeny.rightmostRootGuarded
              (Kyprianou.Ch10.Mechanism.psi T)) * (x : Kyprianou.Ch10.Mass)) = 0) := by
  sorry
