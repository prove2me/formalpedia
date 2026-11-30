-- Prove2me | Theorems.hex_2c.hex_19.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___nat_765a079ca16a
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf___nat_765a079ca16a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:43.974783+00:00
-- url     : https://prove2.me/theorems/2c19475e-8da5-5fa5-9372-29e79ef3767e
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf   nat 765a079ca16a: P2 M Formalism Main Notions N Ln34 framepf   nat 765a079ca16a
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf   nat 765a079ca16a construction uses the P2 M Formalism Main Notions N Ln34 framepf   nat 765a079ca16a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L328-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L328-L350

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L)
    (hfN : ∀ x ∈ W.N T₁, W.map f x ∈ W.N T₂) (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
variable (Ψ₁ : W.EE ⊗[O] LcQ W T₁ π' c →ₗ[W.EE] W.DD T₁) (Ψ₂ : W.EE ⊗[O] LcQ W T₂ π' c →ₗ[W.EE] W.DD T₂)
    (hnat : ∀ x ∈ LamLA W T₁ π' Eπ h' c ⊤,
      Ψ₂ ((framepf_Lmap f hfN π' c).lTensor W.EE x) - W.map f (Ψ₁ x) ∈ JP W T₂ π' Eπ h' M c)
include hnat

theorem P2M_Formalism_MainNotions_N_Ln34_framepf___nat_765a079ca16a (Φ₁ : W.DD T₁ →ₗ[W.EE] W.EE ⊗[O] LcQ W T₁ π' c)
    (Φ₂ : W.DD T₂ →ₗ[W.EE] W.EE ⊗[O] LcQ W T₂ π' c) (lam : O)
    (hΦ₁ : ∀ y ∈ LamPS W T₁ Eπ h' c, Φ₁ y ∈ LamLA W T₁ π' Eπ h' c ⊤)
    (hΦ₂ : ∀ y ∈ LamPS W T₂ Eπ h' c, Φ₂ y ∈ LamLA W T₂ π' Eπ h' c ⊤)
    (hJ₂ : ∀ y ∈ JP W T₂ π' Eπ h' M c, Φ₂ y ∈ JLA W T₂ π' Eπ h' M c)
    (hαβ : ∀ y ∈ LamPS W T₁ Eπ h' c, Ψ₁ (Φ₁ y) - lam • y ∈ JP W T₁ π' Eπ h' M c)
    (hβα : ∀ x ∈ LamLA W T₂ π' Eπ h' c ⊤, Φ₂ (Ψ₂ x) - lam • x ∈ JLA W T₂ π' Eπ h' M c)
    (hsat : ∀ x ∈ LamLA W T₂ π' Eπ h' c ⊤, lam • x ∈ JLA W T₂ π' Eπ h' M c → x ∈ JLA W T₂ π' Eπ h' M c)
    (y₁ : W.DD T₁) (hy₁ : y₁ ∈ LamPS W T₁ Eπ h' c) (hy₂ : W.map f y₁ ∈ LamPS W T₂ Eπ h' c)
    (x₁ : LA W T₁ π' c) (x₂ : LA W T₂ π' c) (hov : LAover W f π' c x₁ x₂)
    (hxy : Φ₁ y₁ - x₁ ∈ JLA W T₁ π' Eπ h' M c) :
    Φ₂ (W.map f y₁) - x₂ ∈ JLA W T₂ π' Eπ h' M c := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_β_nat» := P2M_Formalism_MainNotions_N_Ln34_framepf___nat_765a079ca16a
