-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_JP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:18.325363+00:00
-- url     : https://prove2.me/submissions/d02a85fd-2ad6-4969-b497-439d69c77bc9

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34.UnivLinkPf
theorem _root_.solution {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M : ℕ}
    {c : ZMod n} {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
    (hMF : ModelF W T Pt π' Eπ h' M c α β) (hM : 1 ≤ M) (y : ↥(LamPS W T Eπ h' c))
    (hJ : Submodule.Quotient.mk y = (0 : QLamP W T π' Eπ h' M c)) : (y : W.DD T) ∈ PiNS W T π' M := by
  refine (hMF.2.2.1 M hM le_rfl).1 0 (Submodule.zero_mem _) y.1 y.2 ?_ (Submodule.zero_mem _)
  show α T 0 = _
  rw [map_zero]
  exact hJ.symm
end Formalism.MainNotions.N.Ln34.UnivLinkPf
