-- Prove2me | Theorems.hex_35.hex_c9.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_basis
-- name    : Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:58:09.942905+00:00
-- url     : https://prove2.me/theorems/35c9641e-e7fc-5bae-ad44-035129196f61
-- title:
--   Univ Link Pf: univ Link Pf basis
-- statement:
--   The Univ Link Pf construction uses the univ Link Pf basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L152-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L152-L170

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

theorem Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_basis [StrongRankCondition O] (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n) (S : Submodule O (LcQ W T π' c))
    [Module.Finite O (IIrest W T Pt π' Eπ h' c S)] [Module.Free O (IIrest W T Pt π' Eπ h' c S)] :
    ∃ xb : Fin (finrank O (IIrest W T Pt π' Eπ h' c S)) → ↥(InvL W T Pt π' Eπ h' c S),
      ∀ x : ↥(InvL W T Pt π' Eπ h' c S), ∃ o : Fin (finrank O (IIrest W T Pt π' Eπ h' c S)) → O,
        (x : LA W T π' c) - ∑ i, o i • (xb i : LA W T π' c) ∈ piNL W T Pt π' Eπ h' c 1 := by sorry
