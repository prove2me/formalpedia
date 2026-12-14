-- Prove2me | Theorems.hex_2e.hex_e5.Thm_GlobalTheory_HilbFam_AdeleDen_exists_local
-- name    : GlobalTheory.HilbFam.AdeleDen.exists_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:22.19106+00:00
-- url     : https://prove2.me/theorems/2ee57700-fb8a-554b-b5e1-9be94e5a1318
-- title:
--   Adele Den: exists local
-- statement:
--   The Adele Den construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorPrimeToLFiniteAdele.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorPrimeToLFiniteAdele.lean#L42-L54

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_10.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorPrimeToLFiniteAdele
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_SS_PlacesExt_exists_local
import Theorems.hex_27.hex_38.Thm_GlobalTheory_SchemeHomsFromPoints_exists_local
import Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZM_OpenFamily_Covered_exists_local
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open IsDedekindDomain
open GlobalTheory.CMVal (OF Af lattice IsBaseCond IsFinSetSplitPlacesCoprimeConductor condQ hatO)
open GlobalTheory.LatVal (OneOver)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (a0)
open GlobalTheory GlobalTheory.HilbFam GlobalTheory.HilbFam.AdeleDen

theorem GlobalTheory.HilbFam.AdeleDen.exists_local {E : Type} [Field E] [NumberField E] {l : ℕ} (hl : l.Prime)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (l : 𝓞 E) ∉ w.asIdeal) (x : w.adicCompletion E) :
    ∃ m : ℕ, ¬ l ∣ m ∧ Valued.v ((m : w.adicCompletion E) * x) ≤ 1 := by sorry
