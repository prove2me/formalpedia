-- Prove2me | solution 1 for RamanujanPetersson.RankinFamily.rankinFamily_pure
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T01:44:15.08301+00:00
-- url     : https://prove2.me/submissions/e093f2e1-452f-4736-b3c4-7015d6c66516

import Mathlib
import Definitions.hex_74.hex_40.Def_RPLib_FX_RkF_018
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.Lefschetz RamanujanPetersson.SpaceFillA RamanujanPetersson.SpaceFillB
  RamanujanPetersson.CurveCoh RamanujanPetersson.AlgGrpA RamanujanPetersson.RankinFamily

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] (e : ℕ)
    (hq : Fintype.card Fq = p ^ e) (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    (O : Type) [CommRing O] (T : CoeffTower O) (hT : OTower T l) (hP : PinkTower T l) (d : ℕ)
    (F : RepTower T (Pi1 Fq[X][X] (FractionRing Fq[X][X])) d)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω₀ : Type) [Field Ω₀] [IsAlgClosed Ω₀] [Algebra O Ω₀] (hΩ₀ : Function.Injective (algebraMap O Ω₀))
    (hmono : GeomMono (zclosure ((pi1geo Fq[X][X] (FractionRing Fq[X][X]) (Fintype.card Fq)).map (glΩ F Ω₀))))
    (hK8 : K8aA2 Fq F (ι.comp (algebraMap O E)) p e)
    (Ω : Type) [Field Ω] (Fr : FrobFam Ω p) (m : ℕ) (hm : 0 < m) (u : Fq[X][X] →+* Ω)
    (hu : ∀ a, Fr.fr (e * m) (u a) = u a) (σ : Pi1 Fq[X][X] (FractionRing Fq[X][X]))
    (hσ : Lefschetz.IsFrobPt Fq[X][X] (FractionRing Fq[X][X]) (Fr.fr (e * m)) u σ) :
    ∀ α ∈ ((F0inf F σ⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots,
      ‖α‖ ^ 2 = (Fintype.card Fq : ℝ) ^ m := by
  classical
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      have h1 : 1 < Fintype.card Fq := Fintype.one_lt_card
      simp at hq
      omega
    · exact h
  exact RamanujanPetersson.RankinFamily.pure_A2 hq he l hlq hT hP F E ι Ω₀ hΩ₀ hmono hK8 Ω Fr hm u hu hσ
