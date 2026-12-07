-- Prove2me | solution 1 for GlobalTheory.LvT.Built.Inh.val_tauAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:15:51.391479+00:00
-- url     : https://prove2.me/submissions/a90b5a90-05dc-435f-a742-072aa011a2b6

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsAll
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_0d.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRecordDat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_LvT_Inh_mem_valO
import Theorems.hex_65.hex_05.Thm_GlobalTheory_LvT_Inh_mem_valO_of_below
import Theorems.hex_ce.hex_0b.Thm_GlobalTheory_Mem_Col2_seesPbar_tauAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Inh
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow)
namespace GlobalTheory.LvT.Built.Inh
theorem _root_.solution {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word) (hX : X.AbelianUnramifiedExtensionConditions) {w : HeightOneSpectrum (𝓞 X.K)}
    (hw : ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal) (P : Pr.vT u) (s : Bool) (hs : s = true ↔ seenC Pr u w) (x : X.E) :
    X.emb (tauAt hPr u w P) (if s then x else star x) ∈ GlobalTheory.LvT.Inh.valO w ↔ P.1.valuation X.E x ≤ 1 := by
  rw [GlobalTheory.LvT.Inh.mem_valO_of_below (X.emb (tauAt hPr u w P)) w (pullW (tauAt hPr u w P) w) (fun _ => Iff.rfl), GlobalTheory.LvT.Inh.mem_valO]
  by_cases h : s = true
  · rw [if_pos h, show pullW _ w = P.1 from seesP_tauAt hPr u hX (hs.1 h) P]
  · rw [if_neg h, show pullW _ w = conjPrime₂ P.1 from seesPbar_tauAt hPr u hX hw (mt hs.2 h) P,
      GlobalTheory.CharVal.valuation_conjP, star_star]
end GlobalTheory.LvT.Built.Inh
