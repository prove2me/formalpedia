-- Prove2me | solution 1 for Erdos274.orbitLabel_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:55.918087+00:00
-- url     : https://prove2.me/submissions/eaa5ccf6-df21-4b63-9708-6d4642eeaf77

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_23.hex_5b.Thm_Erdos274_orbitBase_smul
public import Theorems.hex_7b.hex_20.Thm_Erdos274_orbitLift_smul
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable (H : Subgroup G)
variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]
variable {H L}
namespace Erdos274
theorem _root_.solution {ω : Ω} (hc : H ⊓ stabilizer G (orbitBase H ω) ≤ L) (x : H) :
    orbitLabel H L (x • ω) = (x : H ⧸ L.subgroupOf H) * orbitLabel H L ω := by
  have hb : orbitBase H (x • ω) = orbitBase H ω := orbitBase_smul H x ω
  have hc' : H ⊓ stabilizer G (orbitBase H (x • ω)) ≤ L := by rwa [hb]
  simp only [orbitLabel, hc, hc', ↓reduceIte]
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
  set b := orbitBase H ω
  set l' := orbitLift H (x • ω) with hl'
  set l := orbitLift H ω with hl
  have h1 : l' • b = x • ω := by
    have := orbitLift_smul H (x • ω)
    rwa [hb] at this
  have h2 : l • b = ω := orbitLift_smul H ω
  have hstab : (l'⁻¹ * (x * l)) • b = b := by
    rw [mul_smul, mul_smul, h2, ← h1, inv_smul_smul]
  have hmem : ((l'⁻¹ * (x * l) : H) : G) ∈ H ⊓ stabilizer G b :=
    Subgroup.mem_inf.mpr ⟨Subtype.property _,
      mem_stabilizer_iff.mpr (by simpa [Subgroup.smul_def] using hstab)⟩
  exact hc hmem
end Erdos274
