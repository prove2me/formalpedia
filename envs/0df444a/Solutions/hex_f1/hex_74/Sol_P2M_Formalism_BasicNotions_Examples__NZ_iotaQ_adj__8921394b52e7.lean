-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_adj__8921394b52e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:37:50.85511+00:00
-- url     : https://prove2.me/submissions/7fba115b-4aeb-42a5-86cb-cfca885fdab8

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Theorems.hex_0b.hex_63.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
variable {μ : D.what₂.Tup} (s : EE →ₗ[ℂ] S.Amb μ) (hs : ∀ y, S.iota μ (s y) = y)
  (hV : ∀ y, s y ∈ S.V0 μ) (hU : ∀ y, ∀ u ∈ S.Usp μ, inner ℂ u (s y) = 0)
  (hiso : ∀ y z, inner ℂ (s y) (s z) = inner ℂ y z)
include hs hV hU hiso
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : S.iotaQ μ ∘ₗ LinearMap.adjoint (S.iotaQ μ) = LinearMap.id := by
  ext x
  refine ext_inner_right ℂ fun y => ?_
  have hz : s y ∈ S.Qsp μ := (mem_Qsp_iff S s hs hV hU _).mpr (by rw [hs])
  set q := LinearMap.adjoint (S.iotaQ μ) x with hq
  have h1 : inner ℂ q (⟨s y, hz⟩ : S.Qsp μ) = inner ℂ x (S.iotaQ μ ⟨s y, hz⟩) :=
    LinearMap.adjoint_inner_left _ _ _
  have h2 : S.iotaQ μ ⟨s y, hz⟩ = y := hs y
  rw [h2] at h1
  show inner ℂ (S.iota μ (q : S.Amb μ)) y = inner ℂ x y
  rw [← h1, ← hiso, ← (mem_Qsp_iff S s hs hV hU _).mp q.2]
  rfl
end Formalism.BasicNotions.Examples₂.NZ
