-- Prove2me | solution 1 for CrystallineSemistableComparison.B.global_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:29.141545+00:00
-- url     : https://prove2.me/submissions/7a04febc-ac9f-4ba6-a90d-216240f91c9a

import Mathlib
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_51.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsA
import Definitions.hex_bb.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsE
import Definitions.hex_e3.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlue
import Definitions.hex_ce.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlob
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_da.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FLineUniv
import Definitions.hex_0f.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesUp
import Definitions.hex_08.hex_c8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesDown
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Theorems.hex_e6.hex_6f.Thm_CrystallineSemistableComparison_B_ri_pow
import Theorems.hex_82.hex_9d.Thm_CrystallineSemistableComparison_B_P_el_onto
import Theorems.hex_31.hex_10.Thm_CrystallineSemistableComparison_B_P_el_zar
import Theorems.hex_d3.hex_e6.Thm_CrystallineSemistableComparison_B_P_glob
import Theorems.hex_81.hex_ae.Thm_CrystallineSemistableComparison_B_P_rees_up
import Theorems.hex_51.hex_4b.Thm_CrystallineSemistableComparison_B_P_thick_onto
import Theorems.hex_73.hex_33.Thm_CrystallineSemistableComparison_B_P_thick_zar
import Theorems.hex_31.hex_4a.Thm_CrystallineSemistableComparison_B_P_zar
import Theorems.hex_a6.hex_85.Thm_CrystallineSemistableComparison_B_subEl_gT
import Theorems.hex_e9.hex_d4.Thm_CrystallineSemistableComparison_B_subThick_rees
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg CH
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.B
theorem _root_.solution (h : Local l) (d j : ℕ) : ∃ N : ℕ, ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (ε : Eps l)
    (k : Bool) (n : ℕ) (ρ : ℕ → ℕ) (hρ : Slow ρ), n ≠ 0 → (k = false ∨ ρ = 0) → F.Atlas d →
    RI ((Polynomial.X : Polynomial ℤ) ^ N) j (flt F κ ε k n ρ hρ).rees (gT F κ k n) := by
  choose N hN using fun d' => h d' (j + 1)
  refine ⟨((Finset.range (d + 1)).sup N) * (2 * j + 3), fun {O} _ F κ ε k n ρ hρ hn hk 𝒜 => ?_⟩
  rw [pow_mul]
  have hp : (bs l k n).p ≠ 0 := (Fact.out : l.Prime).ne_zero
  have z₁ := fun r => P.thick_zar F (bs l k n) rfl (κb κ k n) ((base l).cris n) 𝒜 hp r
  have z₂ := fun r => P.el_zar F κ 𝒜 k n r
  have onto : ∀ {C : Type 1} [Category.{0} C] (Q : C → Prop), Onto (ObjectProperty.ι Q) Q := fun Q =>
    ⟨inferInstance, inferInstance, fun T => T.property, fun T hT => ⟨⟨T, hT⟩, ⟨Iso.refl _⟩⟩⟩
  refine P.glob _ (gT F κ k n) (fun α T => (𝒜.V α).In T.y.1.2) _ j ?_ ?_ ?_ fun S hS => ?_
  · intro α T T' φ hT
    have e : F.Pt.map (CommRingCat.ofHom (Ideal.quotientMap T'.J φ.φ φ.hle)) T.y.1.2 = T'.y.1.2 :=
      congrArg (fun z => z.1.2) φ.pt
    exact e ▸ (𝒜.V α).in_map _ hT
  · exact (P.rees_up (flt F κ ε k n ρ hρ) _ j).1 fun r => P.zar _ _ _ (onto _) (z₁ (ρ r)) j
  · exact (P.rees_up ((flt F κ ε k n ρ hρ).comap (gT F κ k n)) _ j).1 fun r => P.zar _ _ _ (onto _) (z₂ (ρ r)) j
  · obtain ⟨d', hd', ⟨s⟩⟩ := 𝒜.small S hS
    refine ⟨_, _, _, _, subThick (Fn.Sub.inter 𝒜.V S) (bs l k n) rfl (κb κ k n), subEl κ (Fn.Sub.inter 𝒜.V S),
      gT (Fn.Sub.inter 𝒜.V S).fn κ k n, P.thick_onto _ _ _ _, P.el_onto F κ 𝒜 S k n hn, ⟨eqToIso (subEl_gT κ _ k n)⟩, ?_⟩
    rw [subThick_rees]
    exact ri_pow (Finset.le_sup (f := N) (Finset.mem_range.2 (Nat.lt_succ_of_le hd'))) (hN d' _ κ ε k n ρ hρ hn hk s)
end CrystallineSemistableComparison.B
