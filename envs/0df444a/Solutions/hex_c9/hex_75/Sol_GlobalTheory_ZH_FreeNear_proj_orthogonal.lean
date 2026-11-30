-- Prove2me | solution 1 for GlobalTheory.ZH.FreeNear.proj_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:23:18.412315+00:00
-- url     : https://prove2.me/submissions/c7444714-bc1b-45b4-a01d-2bbb4a748fb3

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Theorems.hex_b6.hex_5c.Thm_GlobalTheory_ZH_FreeNear_avg_mul_avg
import Theorems.hex_9b.hex_7d.Thm_GlobalTheory_ZH_FreeNear_sum_avg
import Theorems.hex_7b.hex_cf.Thm_P2M_GlobalTheory_ZH_FreeNear_isPrimitiveRoot__N_ac877d5e288b
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.FreeNear
theorem _root_.solution [IsDomain o] (T : AddSubgroup S.Gam) (hT : S.IsoFree T) [Fintype (T →+ ZMod S.N)]
    [DecidableEq (T →+ ZMod S.N)] :
    (∀ c c', S.proj T c * S.proj T c' = if c = c' then S.proj T c else 0) ∧ ∑ c, S.proj T c = 1 := by
  obtain ⟨hiso, d, ⟨φ⟩⟩ := hT
  haveI := Fintype.ofFinite T
  have hprim := isPrimitiveRoot_ζN S
  let ψ : AddChar (ZMod S.N) o := AddChar.zmodChar S.N hprim.pow_eq_one
  have hψ : ∀ a, ψ a = 1 → a = 0 := fun a ha => by
    rw [AddChar.zmodChar_apply, hprim.pow_eq_one_iff_dvd] at ha
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt ha a.val_lt)
  have hunit : IsUnit (Nat.card T : o) := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.cast_pow]
    exact S.unit.pow _
  have hu : Ring.inverse (Nat.card T : o) * (Fintype.card T : o) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Ring.inverse_mul_cancel _ hunit
  have hp : ∀ c, S.proj T c = Ring.inverse (Nat.card T : o) • ∑ t : T, ψ (-(c t)) • S.ρ t := fun c => by
    rw [ThetaSys.proj, finsum_eq_sum_of_fintype]
    rfl
  simp only [hp]
  refine ⟨avg_mul_avg ψ hψ (fun t : T => S.ρ t) (fun a b => S.ρ_add _ _ ?_) _ hu,
    sum_avg ψ hψ (fun t : T => S.ρ t) (fun t ht => S.ρ_one _ ?_) _ hu⟩
  · rw [hiso a.2 b b.2, smul_zero]
  · have h : S.r • t = 0 := by
      apply φ.injective
      rw [map_nsmul, map_zero]
      funext i
      have h1 := ht (((ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun _ => ZMod (S.r * S.N)) i)).comp φ.toAddMonoidHom)
      change ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N) (φ t i) = 0 at h1
      change S.r • φ t i = 0
      obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (φ t i)
      rw [← hn, map_natCast, ZMod.natCast_eq_zero_iff] at h1
      rw [← hn, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact Nat.mul_dvd_mul_left _ h1
    exact congrArg Subtype.val h
end GlobalTheory.ZH.FreeNear
