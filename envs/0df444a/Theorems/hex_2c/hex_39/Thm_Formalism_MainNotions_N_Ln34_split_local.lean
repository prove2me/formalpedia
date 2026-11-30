-- Prove2me | Theorems.hex_2c.hex_39.Thm_Formalism_MainNotions_N_Ln34_split_local
-- name    : Formalism.MainNotions.N.Ln34.split_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:30:38.992429+00:00
-- url     : https://prove2.me/theorems/2c39a5d0-fb4a-513e-8ffb-2d0592393ef9
-- title:
--   Ln34: split local
-- statement:
--   The Ln34 construction uses the split local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitROfSteps.lean#L62-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitROfSteps.lean#L62-L272

import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_b6.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitROfSteps
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.N.Ln34.split_local (W : LocWach PD LL O v n) (T Tp : LocLat G Qp LL O) (ι : LatHom T.L Tp.L)
    (π : LatHom Tp.L W.one.L) (κ : G → T.V) (hκ : κ ∈ latticeCocycles T.L) (e : W.DD W.one)
    (π' Eπ : LetA O n) (h' M ρ σ : ℕ) (u : Oˣ)
    (hses : IsSESLat (Qp := Qp) ι π) (he : Formalism.MainNotions.ElementDenominator.IsUnitGen W e)
    (hWk : WKill W π ρ) (hKL : KerLam W ι π π' Eπ h') (hNL : NinLam W Tp Eπ h')
    (hGN : GradN W T π' σ M) (hFP : FrobPiN W T π' M) (hγp : GamPi W Tp π')
    (hmapN : ∀ x ∈ W.N T, W.map ι x ∈ W.N Tp)
    (hu : ∀ (x : W.DD Tp) (a : O), (∀ δ ∈ W.DelF, W.γD Tp δ x = x) → W.map π x = a • e →
      ∀ (y z : W.DD T) (h : (y, z) ∈ W.wachCocyclesDelta T),
        W.map ι y = W.φD Tp x - x → W.map ι z = W.γD Tp W.gamK x - x →
        W.clK T ⟨(y, z), h⟩ = ((u : O) * a) • (Submodule.Quotient.mk (⟨κ, hκ⟩ : ↥(latticeCocycles T.L)) : LatticeCohomology T.L))
    (hker : ∀ w : ↥(W.wachCocyclesDelta T), W.clK T w = 0 ↔ ∃ m : W.DD T, Formalism.MainNotions.DeltaInvariantLattices.DInv W T m ∧
      (w : W.DD T × W.DD T) = (W.φD T m - m, W.γD T W.gamK m - m)) :
    (((PD.p : ℕ) : O) ^ (ρ + σ)) • κ ∈ (⨆ c, JZ W T π' Eπ h' M c) ⊔ latticeCoboundaries T.L := by sorry
