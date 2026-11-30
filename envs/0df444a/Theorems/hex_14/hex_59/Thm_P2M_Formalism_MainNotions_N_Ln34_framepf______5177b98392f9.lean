-- Prove2me | Theorems.hex_14.hex_59.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf______5177b98392f9
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf______5177b98392f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:33:47.815999+00:00
-- url     : https://prove2.me/theorems/1459efff-2184-559b-8066-fc03a7177f99
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf      5177b98392f9: P2 M Formalism Main Notions N Ln34 framepf      5177b98392f9
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf      5177b98392f9 construction uses the P2 M Formalism Main Notions N Ln34 framepf      5177b98392f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L306-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L306-L323

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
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
variable {T : LocLat G Qp LL O} (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
variable {f t t' : LetA O n} (hfΔ : f ∈ W.AΔ) (hf : W.γA W.gamK π' = π' * f)
    (htΔ : t ∈ W.AΔ) (ht : W.γA W.gamK Eπ = Eπ * t)
    (ht'Δ : t' ∈ W.AΔ) (ht' : Eπ = W.γA W.gamK Eπ * t')
include hfΔ hf htΔ ht ht'Δ ht'

theorem P2M_Formalism_MainNotions_N_Ln34_framepf______5177b98392f9 (Ψ : W.EE ⊗[O] LcQ W T π' c →ₗ[W.EE] W.DD T)
    (Φ : W.DD T →ₗ[W.EE] W.EE ⊗[O] LcQ W T π' c) (lam : O)
    (hΨγ : ∀ x ∈ LamLA W T π' Eπ h' c ⊤,
      W.γD T W.gamK (Ψ x) - Ψ (γLA W T π' c x) ∈ JP W T π' Eπ h' M c)
    (hΦ : ∀ y ∈ LamPS W T Eπ h' c, Φ y ∈ LamLA W T π' Eπ h' c ⊤)
    (hJ : ∀ y ∈ JP W T π' Eπ h' M c, Φ y ∈ JLA W T π' Eπ h' M c)
    (hαβ : ∀ y ∈ LamPS W T Eπ h' c, Ψ (Φ y) - lam • y ∈ JP W T π' Eπ h' M c)
    (hβα : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, Φ (Ψ x) - lam • x ∈ JLA W T π' Eπ h' M c)
    (hsat : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, lam • x ∈ JLA W T π' Eπ h' M c → x ∈ JLA W T π' Eπ h' M c)
    (y : W.DD T) (hy : y ∈ LamPS W T Eπ h' c) (hgy : W.γD T W.gamK y ∈ LamPS W T Eπ h' c) :
    Φ (W.γD T W.gamK y) - γLA W T π' c (Φ y) ∈ JLA W T π' Eπ h' M c := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_Ψβ_γ» := P2M_Formalism_MainNotions_N_Ln34_framepf______5177b98392f9
