-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_dirichlet_guards
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T22:11:17.021908+00:00
-- url     : https://prove2.me/submissions/73bfe13b-a1c7-4ab6-b37a-168a0f9010fb

import Mathlib
import Definitions.hex_27.hex_6f.Def_TaoFivePrimes_RHBatch01DirichletArithmetic
import Theorems.hex_13.hex_48.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic00
import Theorems.hex_0f.hex_1c.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic01
import Theorems.hex_6a.hex_2b.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic02
import Theorems.hex_c6.hex_f4.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic03
import Theorems.hex_68.hex_5b.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic04
import Theorems.hex_7e.hex_cb.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic05
import Theorems.hex_69.hex_ab.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic06
import Theorems.hex_9c.hex_66.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic07
import Theorems.hex_ce.hex_a2.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic08
import Theorems.hex_81.hex_94.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic09
import Theorems.hex_34.hex_31.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic10
import Theorems.hex_bd.hex_41.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic11
import Theorems.hex_3d.hex_40.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic12
import Theorems.hex_c9.hex_b6.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic13
import Theorems.hex_bb.hex_65.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic14
import Theorems.hex_cb.hex_95.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic15
import Theorems.hex_87.hex_f4.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic16
import Theorems.hex_2d.hex_b0.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic17
import Theorems.hex_c6.hex_ef.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic18
import Theorems.hex_20.hex_d4.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic19
import Theorems.hex_f1.hex_19.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic20
import Theorems.hex_e4.hex_7a.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic21
import Theorems.hex_84.hex_5b.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic22
import Theorems.hex_90.hex_98.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic23
import Theorems.hex_d2.hex_41.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic24
import Theorems.hex_a3.hex_c6.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic25
import Theorems.hex_30.hex_52.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic26
import Theorems.hex_dd.hex_b4.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic27
import Theorems.hex_6f.hex_03.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic28
import Theorems.hex_4d.hex_07.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic29
import Theorems.hex_e9.hex_12.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic30
import Theorems.hex_b9.hex_ea.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic31
import Theorems.hex_37.hex_d2.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic32
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000
set_option backward.isDefEq.respectTransparency false
theorem solution :
  ∀ n:Nat,1 ≤ n ∧ n≤50000 →
  RHBatch01DirichletArithmetic.guard n (RHBatch01DirichletArithmetic.compute n)=true ∧
  2*(RHBatch01DirichletArithmetic.delta n).natAbs+2^100≤RHBatch01LogData.D ∧
  RHBatch01DirichletArithmetic.bin n≤928 := by
  intro n hn
  let b:=(n-1)/1536
  let c:=((n-1)%1536)/16
  let j:=(n-1)%16
  have hb:b<33:=by dsimp [b];omega
  have hc:c<96:=by dsimp [c];omega
  have hj:j<16:=by dsimp [j];omega
  have he:1536*b+1+16*c+j=n:=by dsimp [b,c,j];omega
  interval_cases b
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic00 c hc' j hj
    have he':1+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic01 c hc' j hj
    have he':1537+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic02 c hc' j hj
    have he':3073+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic03 c hc' j hj
    have he':4609+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic04 c hc' j hj
    have he':6145+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic05 c hc' j hj
    have he':7681+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic06 c hc' j hj
    have he':9217+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic07 c hc' j hj
    have he':10753+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic08 c hc' j hj
    have he':12289+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic09 c hc' j hj
    have he':13825+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic10 c hc' j hj
    have he':15361+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic11 c hc' j hj
    have he':16897+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic12 c hc' j hj
    have he':18433+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic13 c hc' j hj
    have he':19969+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic14 c hc' j hj
    have he':21505+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic15 c hc' j hj
    have he':23041+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic16 c hc' j hj
    have he':24577+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic17 c hc' j hj
    have he':26113+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic18 c hc' j hj
    have he':27649+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic19 c hc' j hj
    have he':29185+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic20 c hc' j hj
    have he':30721+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic21 c hc' j hj
    have he':32257+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic22 c hc' j hj
    have he':33793+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic23 c hc' j hj
    have he':35329+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic24 c hc' j hj
    have he':36865+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic25 c hc' j hj
    have he':38401+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic26 c hc' j hj
    have he':39937+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic27 c hc' j hj
    have he':41473+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic28 c hc' j hj
    have he':43009+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic29 c hc' j hj
    have he':44545+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic30 c hc' j hj
    have he':46081+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<96:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic31 c hc' j hj
    have he':47617+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have hc':c<53:=by omega
    have h:=TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic32 c hc' j hj
    have he':49153+16*c+j=n:=by omega
    rw [he'] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
#print axioms solution
