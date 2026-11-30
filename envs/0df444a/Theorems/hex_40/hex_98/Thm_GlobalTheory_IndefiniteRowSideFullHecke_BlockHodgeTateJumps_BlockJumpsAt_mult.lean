-- Prove2me | Theorems.hex_40.hex_98.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockHodgeTateJumps_BlockJumpsAt_mult
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.BlockJumpsAt.mult
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:39.081542+00:00
-- url     : https://prove2.me/theorems/40986701-6b5f-52c4-9aa0-cfb13c79cd26
-- title:
--   Block Jumps At: mult
-- statement:
--   The Block Jumps At construction uses the mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockHodgeTateJumps.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockHodgeTateJumps.lean#L78-L85

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_35.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockHodgeTateJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
variable {N} (L : LocTheory) (nbr : Br.NBr N)

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.BlockJumpsAt.mult {π : N.X i} {w : HeightOneSpectrum (𝓞 H.E)} {hw : w ∈ placesOver H.E (N.l i)}
    {τ : Br.Kw nbr i w hw →ₐ[ℚ_[N.l i]] Br.LL nbr i w hw} (h : BlockJumpsAt i r ρ L nbr π w hw τ) (a : ℤ) :
    multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (rTwO N i r π))) τ a =
      multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (WpO N i ρ π))) τ a +
        if 0 ≤ a ∧ a < (R.t : ℤ) then 1 else 0 := by sorry
