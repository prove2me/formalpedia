-- Prove2me | solution 1 for RamanujanPetersson.EtCupA.relative_cupPairing_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T11:02:53.012459+00:00
-- url     : https://prove2.me/submissions/e32de1db-9d05-42ab-88a3-8c97ad0a7cee

import Mathlib
import Definitions.hex_fd.hex_01.Def_RPLib_FX_EtCupA_064
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
    {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
    {U : Scheme.{0}} [IsNoetherian U] (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
    [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]
    (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
    (k : A1 K ⟶ U) (hk : RamanujanPetersson.EtCupA.secL gS σ hσ (A1.toSpecK K) = k ≫ ι)
    (F : EtSh Λ U) (hL : IsLisseProj Λ F)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    ∃ (b₁ : IsIso (((stSq K gS ι σ hσ k hk).bcS Λ 1).app F))
      (b₂ : IsIso (((stSq K gS ι σ hσ k hk).bcS Λ 1).app (dualSh F)))
      (d : IsIso (dualCmp Λ (stSq K gS ι σ hσ k hk).gX F))
      (hF' : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj ((pull k Λ).obj F)))
      (hM' : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj ((pull k Λ).obj F)))
      (hD' : FreeClosedStalks Λ (dualSh ((pull k Λ).obj F))),
      (pullTensMap Λ σ (((cU K gS ι).Rshriek Λ 1).obj F) (((cU K gS ι).Rshriek Λ 1).obj (dualSh F)) ≫
          (((stSq K gS ι σ hσ k hk).isoS 1 F b₁).hom ⊗ₘ
            ((stSq K gS ι σ hσ k hk).dualIsoS 1 F b₂ d).hom)) ≫
          cupAbs K Λ p l hl m hΛ ((pull k Λ).obj F) hF' hM' hD' =
        (pull σ Λ).map (cupRel K Λ p l hl m hΛ gS ι F hF hM hD) ≫ (twPull K Λ (l ^ m) σ (-1)).hom := by
  exact ⟨isIso_bcS_stSq K gS ι σ hσ k hk Λ p l hl m hΛ 1 F, isIso_bcS_stSq K gS ι σ hσ k hk Λ p l hl m hΛ 1 (dualSh F),
    isIso_dualCmp k hL, fun q hq => isZero_stSq K gS ι σ hσ k hk Λ p l hl m hΛ q F (hF q hq),
    free_stSq K gS ι σ hσ k hk Λ p l hl m hΛ 1 F hM, free_dual_fibre K gS ι σ hσ k hk Λ F hL hD,
    cupRel_stalk_lisse K gS ι σ hσ k hk Λ p l hl m hΛ F hL hF hM hD⟩
