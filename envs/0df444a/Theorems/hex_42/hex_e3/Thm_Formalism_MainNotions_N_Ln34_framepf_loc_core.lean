-- Prove2me | Theorems.hex_42.hex_e3.Thm_Formalism_MainNotions_N_Ln34_framepf_loc_core
-- name    : Formalism.MainNotions.N.Ln34.framepf_loc_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:30:27.936498+00:00
-- url     : https://prove2.me/theorems/42e3d7f3-a9f2-5c17-8499-2579e4a218a4
-- title:
--   Ln34: framepf loc core
-- statement:
--   The Ln34 construction uses the framepf loc core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L208-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L208-L255

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_e2.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLocC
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
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (Ct : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O)
include Ct

theorem Formalism.MainNotions.N.Ln34.framepf_loc_core (hc : IsCrys PD T.ρ) (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (hQ0 : PowerSeries.constantCoeff (W.lev c ζ W.Q) = 0)
    (hQ1 : PowerSeries.coeff 1 (W.lev c ζ W.Q) ≠ 0)
    (hneg : ∀ (x : ↥(W.N T)) (k : ℤ), k < 0 → W.levN T (c - 1) 1 x k = 0) (R : ℕ) {m : ℕ}
    (a : Fin m → LetA O n) (h : Fin m → ↥(W.N T))
    (hmid : ∀ j (r : ℤ), 1 ≤ r → r < R → Ct.levB T (c - 1) 1 (h j) r = 0)
    (g : LetA O n) (hg : ∀ j < R, PowerSeries.coeff j (W.lev c ζ g) = 0) (p : W.DD T)
    (hp : p ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T)))) (u : W.DD T)
    (hu : u = ∑ j, ((letE c : LetA O n) * a j) • W.φD T (h j : W.DD T) + g • p)
    (k : ℕ) (hk : W.Q ^ k • u ∈ W.N T) (i : ℤ) (hi : i < k + R) :
    W.levN T c ζ ⟨_, hk⟩ i =
      ∑ j, serC (W.lev c ζ (W.Q ^ k) * W.lev c ζ (a j)) (valAt W T c ζ (h j : W.DD T)) i := by sorry
