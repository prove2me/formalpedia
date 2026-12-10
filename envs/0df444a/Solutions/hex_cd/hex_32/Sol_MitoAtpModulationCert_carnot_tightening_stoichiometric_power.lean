-- Prove2me | solution 1 for MitoAtpModulationCert.carnot_tightening_stoichiometric_power
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:58:23.253413+00:00
-- url     : https://prove2.me/submissions/bd92f859-7fdb-4d24-b73d-de04b9cc7c7c

theorem solution (P_atp T T_rad P_in : Int)
    (hP : 0 < P_atp) (hT : 0 < T) (hLT : T < T_rad)
    (hCarnot : P_atp * T_rad <= P_in * (T_rad - T)) :
    P_atp * (T_rad - T) < P_in * (T_rad - T) /\
    P_atp < P_in := by
  have _hDiff : 0 < T_rad - T := by omega
  have h1 : P_atp * (T_rad - T) < P_atp * T_rad := Int.mul_lt_mul_of_pos_left (by omega) hP
  have h2 : P_atp * (T_rad - T) < P_in * (T_rad - T) := by omega
  have h3 : P_atp < P_in := by
    by_cases h : P_atp < P_in
    · exact h
    · have hle : P_in <= P_atp := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 <= T_rad - T)
      omega
  exact ⟨h2, h3⟩
