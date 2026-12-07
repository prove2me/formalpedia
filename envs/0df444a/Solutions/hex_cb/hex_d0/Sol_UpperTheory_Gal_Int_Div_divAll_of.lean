-- Prove2me | solution 1 for UpperTheory.Gal.Int.Div.divAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:12:06.015326+00:00
-- url     : https://prove2.me/submissions/c8ef3c3b-91f1-428d-b7c7-b873e988f102

import Mathlib
import Definitions.hex_c1.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_InsideRefl
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
import Definitions.hex_61.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PhiOfDivOf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.BlockSum (blockRep)
open PositivityTheory.AutomorphicGaloisHodgeTate.Div (DivWCoreLac SenWLac HTLac IsSSMat)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Div
namespace UpperTheory.Gal.Int.Div
theorem _root_.solution (h1 : DetEx) (h2 : DivDet) (h3 : PhiSeed) (h4 : DivOne) (h5 : DivUniq) (h6 : IsoMove) (h7 : FrobeniusCondition)
    (h8 : JumpCondition) (h9 : SubLoc) : DivAll := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha d hd U hU ⟨d₀, ρ₀, h₀⟩
  obtain ⟨ψ, hψ⟩ := h1 E Ω l ι a ha U hU
  obtain ⟨r, hr, -, -⟩ := h4 E Ω l ι a d hd U hU ψ hψ d₀ ρ₀ h₀
  have hdet := h2 E Ω l ι a d hd U hU ψ hψ r hr
  refine ⟨r, hr, fun dd ρ hρ w => ?_⟩
  obtain ⟨r', hr', hin', hco'⟩ := h4 E Ω l ι a d hd U hU ψ hψ dd ρ hρ
  obtain ⟨m1, m2⟩ := h6 _ _ a dd r' r ρ (h5 E Ω l ι a d hd U hU r' r hr' hr)
  refine ⟨fun hw hl B hB hg he => h7 E Ω l ι a dd U ψ hψ r ρ (m1 hin') hdet w hw hl B hB hg he, fun hc hj => ?_,
    fun hw B hB hg hk => h3 E Ω l ι a dd U ψ hψ r ρ hρ.1 hρ.2.1 (m1 hin') hdet w hw B hB hg hk⟩
  refine h8 E Ω l ι a dd U r ρ hr.2.1 (m2 hco') w (fun P AI hT A h O _ _ _ Bw hBw => ?_) hj
  exact ((h9 E Ω l a dd r ρ hρ.2.1 (m1 hin') ι w P AI hT A h O Bw hBw).1 (hc P AI hT A h O Bw hBw)).1
end UpperTheory.Gal.Int.Div
