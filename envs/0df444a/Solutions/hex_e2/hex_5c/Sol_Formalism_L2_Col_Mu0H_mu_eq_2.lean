-- Prove2me | solution 2 for Formalism.L2.Col.Mu0H_mu_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:48:26.060251+00:00
-- url     : https://prove2.me/submissions/0b0bff9e-23b3-4ac0-8a3d-96e631898377

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_3f.hex_fd.Thm_Formalism_L2_Col_GSD_Slice_mu_all
import Theorems.hex_20.hex_80.Thm_Formalism_L2_Col_integral_delta_ne_bot
import Theorems.hex_18.hex_da.Thm_Formalism_L2_Col_colDel_dia
import Theorems.hex_4c.hex_36.Thm_Formalism_L2_Col_colRat
import Theorems.hex_c2.hex_01.Thm_Formalism_L2_Col_thl_colDel_isLattice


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
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (σ : (colGSD W Ch u 0).Slice (DiaG X.E (Pr.vT u))) :
    (Mu0H W Ch hX u).mu = (σ.WH (colOk W Ch hX u 0)).mu := by
  have := hX.cplxK
  let _ : ∀ P : {P // P ∈ Pr.vT u}, Fintype (𝓞 X.E ⧸ P.1.asIdeal)ˣ := fun P => fintypeResU P.1
  exact σ.mu_all (colRat W Ch hX u 0) (colOk W Ch hX u 0) (thl_colDel_isLattice W Ch u 0)
    (colDel_dia W Ch u 0) (integral_delta_ne_bot W Ch hX hPr hbig u)
end Formalism.L2.Col
