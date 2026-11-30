-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.val_natCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:18:54.217133+00:00
-- url     : https://prove2.me/submissions/8b0a7588-f8cf-48c5-a98d-ed6de3082095

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_4b.hex_f6.Thm_GlobalTheory_NormSum_VacInt_pr_dvd_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} (h : ¬ pr v ∣ n) :
    Valued.v ((n : ℕ) : v.adicCompletion ℚ) = 1 := by
  rw [pr_dvd_iff] at h
  have h1 := (v.valuation_eq_one_iff_notMem (K := ℚ)).mpr h
  have h2 := v.valuedAdicCompletion_eq_valuation' (K := ℚ) ((n : ℕ) : ℚ)
  have h3 : (algebraMap ℚ (v.adicCompletion ℚ)) ((n : ℕ) : ℚ) =
    ((n : ℕ) : v.adicCompletion ℚ) := map_natCast _ _
  rw [← h3]
  have h4 : (((n : ℕ) : 𝓞 ℚ) : ℚ) = ((n : ℕ) : ℚ) :=
    map_natCast (algebraMap (𝓞 ℚ) ℚ) _
  exact h2.trans (h4 ▸ h1)
end GlobalTheory.NormSum.VacInt
