-- Prove2me | solution 1 for Formalism.L2.Col.host_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:58:59.517482+00:00
-- url     : https://prove2.me/submissions/36c96505-8f3d-47ca-ae66-75aff5198018

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_6d.hex_b3.Thm_Formalism_L2_Col_j_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Host.Frame.iso_coe



set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
namespace Formalism.L2.Col
theorem _root_.solution {R : Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (c : 𝓞 H.EQ → 𝓞 H.EQ)
    (hc : ∀ x, ((c x : 𝓞 H.EQ) : H.EQ) = cLL ι H.EQ (x : H.EQ))
    (P1 : Ideal (𝓞 H.EQ)) (hP1 : P1.IsPrime) (hP0 : P1 ≠ ⊥) : ¬ ∀ x, c x - x ∈ P1 := by
  obtain ⟨T⟩ := Frame.exists H
  intro hall
  let φ : 𝓞 H.E ≃+* 𝓞 H.EQ := RingOfIntegers.mapRingEquiv (T.iso : H.E ≃+* H.EQ)
  let P0 : Ideal (𝓞 H.E) := P1.comap (φ : 𝓞 H.E →+* 𝓞 H.EQ)
  have hprime : P0.IsPrime := Ideal.comap_isPrime _ _
  have hne : P0 ≠ ⊥ := by
    intro h0
    apply hP0
    rw [eq_bot_iff]
    intro y hy
    have h1 : φ.symm y ∈ P0 := by
      show φ (φ.symm y) ∈ P1
      rw [RingEquiv.apply_symm_apply]
      exact hy
    rw [h0, Ideal.mem_bot] at h1
    have h2 : y = φ (φ.symm y) := (RingEquiv.apply_symm_apply φ y).symm
    rw [h2, h1, map_zero]
    exact Ideal.zero_mem _
  refine H.der.unramEF P0 hprime hne ?_
  intro x
  show φ (H.conj • x - x) ∈ P1
  have h1 : φ (H.conj • x) = c (φ x) := by
    apply RingOfIntegers.ext
    rw [hc]
    show T.iso (H.conj (x : H.E)) = cLL ι H.EQ (T.iso (x : H.E))
    apply Subtype.ext
    rw [cLL_coe, T.iso_coe, T.iso_coe, j_conj T ι]
  rw [map_sub, h1]
  exact hall (φ x)
end Formalism.L2.Col
