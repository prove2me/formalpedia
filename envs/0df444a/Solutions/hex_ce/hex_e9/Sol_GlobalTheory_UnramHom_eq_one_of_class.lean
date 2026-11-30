-- Prove2me | solution 1 for GlobalTheory.UnramHom.eq_one_of_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:00.590142+00:00
-- url     : https://prove2.me/submissions/de686f68-a0cb-4466-aad2-dbab256a6662

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_HeckeGal_continuous_liftAb
import Theorems.hex_27.hex_45.Thm_GlobalTheory_HeckeGal_liftAb_toAb
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeckeGal_toAb_surjective
import Theorems.hex_94.hex_f6.Thm_GlobalTheory_Mem_Chr_finPartI_mem_unitIdl
import Theorems.hex_43.hex_a5.Thm_GlobalTheory_Mem_LocTriv_tendsto_part
import Theorems.hex_7f.hex_d8.Thm_GlobalTheory_Mem_UnitIndex_ker_classHom_le
import Theorems.hex_07.hex_54.Thm_GlobalTheory_RingCls_map_finPartI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.UnramHom
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.HeckeGal GlobalTheory.Mem.UnitIndex Filter
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace GlobalTheory.UnramHom
theorem _root_.solution [IsTotallyComplex E] {art : Ideles E →* Gab E Ω} (ha : IsGlobalArtin art)
    {B : Type} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B] (φ : G E Ω →* B) (hφ : Continuous φ)
    (A : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω) (hA : ∀ v, IsPlaceOver (A v) v)
    (hI : ∀ v, ∀ σ ∈ Ine (F := E) (A v), φ σ = 1) (σ : G E Ω)
    (hσ : toAb E Ω σ ∈ (classHom E).ker.map art) : φ σ = 1 := by
  obtain ⟨x, hx, e⟩ := hσ
  let ψ : Ideles E →* B := (liftAb φ hφ).comp art
  have hψ : Continuous ψ := (continuous_liftAb φ hφ).comp ha.quot.continuous
  have ho : IsOpen (ψ.ker : Set (Ideles E)) := (isOpen_discrete {1}).preimage hψ
  have hfin : Finite ψ.range := by
    refine ((isCompact_range hφ).finite_of_discrete.subset ?_).to_subtype
    rintro _ ⟨y, rfl⟩
    obtain ⟨τ, hτ⟩ := toAb_surjective (art y)
    exact ⟨τ, by rw [MonoidHom.comp_apply, ← hτ, liftAb_toAb]⟩
  have hu : ∀ v x, IsUnitAt v x → ψ (localIdele E v x) = 1 := fun v y hy => by
    obtain ⟨τ, hτ, e⟩ := (ha.ine v (A v) (hA v) _).1 ⟨y, hy, rfl⟩
    rw [MonoidHom.comp_apply, ← e, liftAb_toAb, hI v τ hτ]
  have hle : unitIdl E ⊔ (diagUnits E).range ≤ ψ.ker := by
    refine sup_le (fun b hb => ?_) ?_
    · have e1 : ψ (finPartI E b) = ψ b := congrArg Subtype.val (GlobalTheory.RingCls.map_finPartI ψ.rangeRestrict b)
      rw [MonoidHom.mem_ker, ← e1]
      refine (ψ.ker.isClosed_of_isOpen ho).mem_of_tendsto
        (GlobalTheory.Mem.LocTriv.tendsto_part (finPartI_mem_unitIdl.2 hb) fun _ => rfl) (Eventually.of_forall fun S => ?_)
      refine Subgroup.prod_mem _ fun v _ => ?_
      exact hu v _ (hb v)
    · rintro _ ⟨k, rfl⟩
      have hk : diagUnits E k ∈ art.ker := by
        rw [ha.ker]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨k, rfl⟩)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hk, map_one]
  have := MonoidHom.mem_ker.1 (hle (ker_classHom_le E hx))
  rwa [MonoidHom.comp_apply, e, liftAb_toAb] at this
end GlobalTheory.UnramHom
