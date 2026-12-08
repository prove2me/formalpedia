-- Prove2me | solution 1 for Formalism.L2.Col.duStarC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:13:17.27583+00:00
-- url     : https://prove2.me/submissions/dbbeb157-6765-4263-8849-a61cacbea2aa

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_1c.hex_c8.Thm_Formalism_L2_Col_rec_free0
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e5.hex_f1.Thm_Formalism_L2_Col_card_formCl
import Theorems.hex_0a.hex_55.Thm_Formalism_L2_Col_finrank_colV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
variable {σ₀ : X.K →+* ℂ}
namespace Formalism.L2.Col
theorem _root_.solution (Ch : Chars X Pr R.m) (hΛ : Λ 0 = colLev Ch 0) (hX : X.Ok) (hPr : Pr.Ok)
    (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) : (duStarC W Λ u : ℝ) = dstarC W Ch u := by
  have key : ∀ Λ' : LevFam X.E X.K (R.N 0) Pr.vGs, Λ' = colLev Ch 0 →
      (Nat.card (formGSD (colVal W u 0 ∅ Pr.vGs) Λ').Cl * Module.finrank X.K (colVal W u 0 (∅ : Finset _) Pr.vGs).V : ℕ) =
        (Nat.card (formGSD (colVal W u 0 ∅ Pr.vGs) (colLev Ch 0)).Cl * Module.finrank X.K (colVal W u 0 (∅ : Finset _) Pr.vGs).V : ℕ) := by
    rintro _ rfl
    rfl
  unfold duStarC
  rw [key (Λ 0) hΛ, Nat.cast_mul, card_formCl _ _ hX (rec_free0 Ch hX hPr hbig u)]
  have hV : Module.finrank X.K (colVal W u 0 (∅ : Finset (HeightOneSpectrum (𝓞 X.E))) Pr.vGs).V = ∏ τ, dimC W u τ :=
    finrank_colV W u
  rw [hV, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  unfold dstarC massk IpiC
  push_cast
  ring
end Formalism.L2.Col
