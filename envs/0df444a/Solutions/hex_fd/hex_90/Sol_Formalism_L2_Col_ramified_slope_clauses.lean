-- Prove2me | solution 1 for Formalism.L2.Col.ramified_slope_clauses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:44:45.076497+00:00
-- url     : https://prove2.me/submissions/9d8b2d20-2687-483e-9e8a-7fa404c43fda

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_70.hex_87.Thm_Formalism_L2_Col_MramH_mu
import Theorems.hex_2e.hex_ae.Thm_Formalism_L2_Col_MramH_muMax_le
import Theorems.hex_c0.hex_70.Thm_Formalism_L2_Col_card_MramH_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (hT : 2 < Pr.T u) :
    (Fintype.card (MramH W Ch hX u).ι : ℝ) =
      (Fintype.card (Mu0H W Ch hX u).ι : ℝ) * (1 - 1 / ((Pr.T u : ℝ) - 1)) ^ X.f ∧
    Formalism.HN.muDef (MramH W Ch hX u).b (MramH W Ch hX u).X (MramH W Ch hX u).L =
      Formalism.HN.muDef (Mu0H W Ch hX u).b (Mu0H W Ch hX u).X (Mu0H W Ch hX u).L -
        (X.f : ℝ) * Real.log ((Pr.T u : ℝ) - 1) / ((Pr.T u : ℝ) - 2) ∧
    Formalism.HN.muMaxDef (MramH W Ch hX u).b (MramH W Ch hX u).X (MramH W Ch hX u).L ≤
      Formalism.HN.muMaxDef (Mu0H W Ch hX u).b (Mu0H W Ch hX u).X (Mu0H W Ch hX u).L := by
  exact ⟨card_MramH_eq W Ch hX hPr hbig u hT, MramH_mu W Ch hX hPr hbig u hT, MramH_muMax_le W Ch hX hPr hbig u hT⟩
