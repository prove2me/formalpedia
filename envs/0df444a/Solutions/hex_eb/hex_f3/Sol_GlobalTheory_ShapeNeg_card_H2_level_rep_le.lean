-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.card_H2_level_rep_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:29.626256+00:00
-- url     : https://prove2.me/submissions/4ef66657-f4b8-445f-b3f8-36e43c60085e

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_fd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuotStatement
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH2LevelRepOneLe
import Theorems.hex_7e.hex_61.Thm_GlobalTheory_ShapeNeg_finite_card_dual
import Theorems.hex_db.hex_ca.Thm_GlobalTheory_T_finite_card_torsionLevel_fractionRingQuot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
namespace GlobalTheory.ShapeNeg
theorem _root_.solution :
    Formalism.GaloisCohomology.LocalTateDualityK → ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)},
    FiniteDimensional ℚ_[p] K → ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] {ϖ : O}, Irreducible ϖ → ∀ {M : Type} [AddCommGroup M] [Module O M],
    (M ≃ₗ[O] Formalism.NG.KO O) → ∀ (ρ : Representation O (Formalism.GaloisCohomology.GK p K) M)
    (h : ((p : O) ^ 1) ∈ Ideal.span {ϖ ^ 1}),
    letI := GlobalTheory.ShapeNeg.levZ (M := M) p 1 h
    ReciprocityTheory.Gal.ContAction (GlobalTheory.ShapeNeg.levRepZ p 1 h ρ) →
    Nat.card (ReciprocityTheory.Gal.H2 (GlobalTheory.ShapeNeg.levRepZ p 1 h ρ)) ≤ Nat.card (IsLocalRing.ResidueField O) := by
  intro hT p _ K hK O _ _ _ _ ϖ hϖ M _ _ e ρ h
  letI := GlobalTheory.ShapeNeg.levZ (M := M) p 1 h
  intro hc
  obtain ⟨hfin, hcard⟩ := GlobalTheory.T.finite_card_torsionLevel_fractionRingQuot hϖ e 1
  haveI : Finite (Lev M (ϖ ^ 1)) := hfin
  haveI : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  obtain ⟨⟨eH⟩, -, -, -, hb⟩ := hT p K hK 1 (Lev M (ϖ ^ 1)) (levRepZ p 1 h ρ) one_pos hc
  set ρ' := levRepZ p 1 h ρ
  set χ := Formalism.GaloisCohomology.cycK p K 1

  let W := ↥(H0 ((twDual χ ρ').comp (MonoidHom.id _)))
  haveI : Finite (TDual (ZMod (p ^ 1)) (Lev M (ϖ ^ 1))) :=
    (finite_card_dual (F := ZMod (p ^ 1)) (V := Lev M (ϖ ^ 1))).1
  haveI : Finite W := Subtype.finite
  have hW : Nat.card W ≤ Nat.card (Lev M (ϖ ^ 1)) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (finite_card_dual (F := ZMod (p ^ 1)) (V := Lev M (ϖ ^ 1))).2.le
  obtain ⟨hfd, hcd⟩ := finite_card_dual (F := ZMod (p ^ 1)) (V := W)
  let E := LinearEquiv.congrRight (M := W) eH
  haveI : Finite (W →ₗ[ZMod (p ^ 1)] H2 ((charRep χ).comp (MonoidHom.id _))) :=
    Finite.of_equiv _ E.symm.toEquiv
  have h1 : Nat.card (H2 ρ') ≤ Nat.card (W →ₗ[ZMod (p ^ 1)] H2 ((charRep χ).comp (MonoidHom.id _))) :=
    Nat.card_le_card_of_injective _ hb.1
  have h2 : Nat.card (W →ₗ[ZMod (p ^ 1)] H2 ((charRep χ).comp (MonoidHom.id _))) = Nat.card W :=
    (Nat.card_congr E.toEquiv).trans hcd
  calc Nat.card (H2 ρ') ≤ Nat.card W := h1.trans h2.le
    _ ≤ Nat.card (Lev M (ϖ ^ 1)) := hW
    _ = Nat.card (IsLocalRing.ResidueField O) := hcard.trans (pow_one _)
end GlobalTheory.ShapeNeg
