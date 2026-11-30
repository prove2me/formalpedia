-- Prove2me | Theorems.hex_0c.hex_3c.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf____nat_07be893d2dba
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf____nat_07be893d2dba
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:40.298916+00:00
-- url     : https://prove2.me/theorems/0c3c842e-1bfd-510e-bac1-ab51ebbee05e
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf    nat 07be893d2dba: P2 M Formalism Main Notions N Ln34 framepf    nat 07be893d2dba
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf    nat 07be893d2dba construction uses the P2 M Formalism Main Notions N Ln34 framepf    nat 07be893d2dba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L260-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L260-L310

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_MainNotions_N_Ln34_framepf____nat_07be893d2dba (hu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (huE : IsUnit (algebraMap (LetA O n) W.EE Eπ)) (hΔπ : ∀ δ ∈ W.DelF, W.γA δ π' = π')
    (u : LetA O n) (huΔ : u ∈ W.AΔ) (hφ : W.φA π' ^ M = π' ^ M * Eπ ^ (4 * h') * u)
    (hh₁ : LcQ W T₁ π' c →ₗ[O] W.DD T₁) (hh₂ : LcQ W T₂ π' c →ₗ[O] W.DD T₂)
    (hnat : ∀ ℓ, hh₂ (framepf_Lmap f hfN π' c ℓ) - W.map f (hh₁ ℓ) ∈ PiNS W T₂ π' M)
    (Ψ₁ : W.EE ⊗[O] LcQ W T₁ π' c →ₗ[W.EE] W.DD T₁) (hΨ₁ : ∀ e ℓ, Ψ₁ (e ⊗ₜ ℓ) = e • W.φD T₁ (hh₁ ℓ))
    (Ψ₂ : W.EE ⊗[O] LcQ W T₂ π' c →ₗ[W.EE] W.DD T₂) (hΨ₂ : ∀ e ℓ, Ψ₂ (e ⊗ₜ ℓ) = e • W.φD T₂ (hh₂ ℓ))
    (x : LA W T₁ π' c) (hx : x ∈ LamLA W T₁ π' Eπ h' c ⊤) :
    Ψ₂ ((framepf_Lmap f hfN π' c).lTensor W.EE x) - W.map f (Ψ₁ x) ∈ JP W T₂ π' Eπ h' M c := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_Ψα_nat» := P2M_Formalism_MainNotions_N_Ln34_framepf____nat_07be893d2dba
