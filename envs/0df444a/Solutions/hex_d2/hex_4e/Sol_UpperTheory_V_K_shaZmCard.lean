-- Prove2me | solution 1 for UpperTheory.V.K.shaZmCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:50.654659+00:00
-- url     : https://prove2.me/submissions/c2fbf992-d2e6-4348-b419-798e450f637b

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_b8.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ShaFrom
import Definitions.hex_6a.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardHomQZ
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_11.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_7c.hex_7e.Thm_UpperTheory_V_Kum_cardHomQZ
import Theorems.hex_dc.hex_75.Thm_UpperTheory_V_Kum_shaZm
import Theorems.hex_d0.hex_e7.Thm_UpperTheory_V_Kum_zmodToQZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit UpperTheory.V UpperTheory.V.Kum UpperTheory.V.K
namespace UpperTheory.V.K
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (D : LData L Ω l), IsTotallyComplex L → Nat.card (ShaZm D 1 0) ≤ classNumber L := by
  intro l hl L Ω _ _ _ _ _ D hL
  obtain ⟨hinj, hmap⟩ := UpperTheory.V.Kum.shaZm L Ω l D 1 (Or.inr (nrRealPlaces_eq_zero_iff.2 hL))
  obtain ⟨ι, hι, -⟩ := zmodToQZ l 1
  have hc := UpperTheory.V.Kum.cardHomQZ l (Additive (ClassGroup (𝓞 L)))
  have hf : Finite (Additive (ClassGroup (𝓞 L)) →+ QZ l) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hl.out.ne_zero)
  let f : ClDual L l (ZMod (l ^ 1)) (ZMod (l ^ 1)) → (Additive (ClassGroup (𝓞 L)) →+ QZ l) := fun θ =>
    AddMonoidHom.mk' (fun c => ι (θ.1 c.toMul)) fun a b => by rw [toMul_add, θ.2.1, map_add]
  have hfi : Function.Injective f := fun a b h =>
    Subtype.ext (funext fun c => hι (DFunLike.congr_fun h (Additive.ofMul c)))
  have hfin : Finite (ClDual L l (ZMod (l ^ 1)) (ZMod (l ^ 1))) := Finite.of_injective f hfi
  have h1 : Nat.card (ShaZm D 1 0) = Nat.card ((ShaZm D 1 0).map (resZm D 1)) :=
    Nat.card_congr (Submodule.equivMapOfInjective _ hinj _).toEquiv
  have h2 : Nat.card ((ClDual L l (ZMod (l ^ 1)) (ZMod (l ^ 1))).map
      (LinearMap.funLeft (ZMod (l ^ 1)) (ZMod (l ^ 1)) (artCl L Ω))) ≤ Nat.card (ClDual L l (ZMod (l ^ 1)) (ZMod (l ^ 1))) :=
    Nat.card_le_card_of_surjective _ (LinearMap.submoduleMap_surjective _ _)
  have h3 := Nat.card_le_card_of_injective f hfi
  have h4 : l ^ (Nat.card (Additive (ClassGroup (𝓞 L)))).factorization l ≤ Nat.card (Additive (ClassGroup (𝓞 L))) :=
    Nat.ordProj_le l Nat.card_pos.ne'
  have h5 : Nat.card (Additive (ClassGroup (𝓞 L))) = classNumber L := by
    rw [classNumber, ← Nat.card_eq_fintype_card]; rfl
  rw [h1, hmap]
  omega
end UpperTheory.V.K
