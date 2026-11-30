-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_ModelFPf__Di_le_top_d449c7f98606
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:24.379815+00:00
-- url     : https://prove2.me/submissions/7779d805-af05-4655-8a7d-712c7570149a

import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_57.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExtPfMultVEqZero
import Definitions.hex_04.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfC
import Theorems.hex_57.hex_78.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_FilC_top
import Theorems.hex_3c.hex_c1.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_levN_fil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
variable {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop}
namespace Formalism.MainNotions.N.Ln34.ModelFPf
theorem _root_.solution (hp4 : Formalism.MainNotions.DeltaInvariantLattices.p4 W Pt T) {ζ : LL} {τ : K →ₐ[Qp] LL} (hPt : Pt c ζ τ)
    (hj : JumpsInV PD T.ρ τ (Set.Icc (-(h' : ℤ)) h')) :
    Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ≤ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-(h' : ℤ)) := by
  rw [← (hp4.2 c ζ τ hPt).1.2]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, k, hk, rfl⟩
  exact FilC_top T h' τ hj _ (Submodule.mem_inf.1 (levN_fil W T c hp4 hPt ⟨_, hk⟩ k)).2
end Formalism.MainNotions.N.Ln34.ModelFPf
