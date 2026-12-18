-- Prove2me | Theorems.hex_17.hex_c0.Thm_GlobalTheory_Transport_LevelDatum_cond_iff
-- name    : GlobalTheory.Transport.LevelDatum.cond_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:58:20.038385+00:00
-- url     : https://prove2.me/theorems/17c0e21c-10bf-5ed3-9837-db93f108a78e
-- title:
--   Level Datum: cond iff
-- statement:
--   The Level Datum construction uses the cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PhiTTransport.lean#L129-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PhiTTransport.lean#L129-L185

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_c1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubLtOfHasRes
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8b.hex_1a.Thm_Formalism_FourierDecayAlt_P_Wd1_cond_iff
import Theorems.hex_71.hex_ff.Thm_Formalism_FourierDecayAlt_P_Wd6_cond_iff
import Theorems.hex_e3.hex_8d.Thm_Formalism_FourierDecayAlt_P_Wd7_cond_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.LevelDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
variable {hc : Formalism.BasicNotions.CMData F E}
variable {a b : ℕ}
variable {ST SG Q SG' Q' : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Transport.LevelDatum.cond_iff {g : GL (Fin a) (AfE F E)} {g' : GL (Fin b) (AfE F E)} {p : DecoF E a ST SG Q} {p' : DecoF E b ST SG' Q'}
    (hg : IsPtOf hc g p) (hg' : IsPtOf hc g' p') (P : ST) {ia : Fin a} {ib : Fin b} (ha : ia.1 + 1 = a) (hb : ib.1 + 1 = b)
    (x : HomE E a b) :
    (∀ z ∈ p.deco.1.at P.1, x z ∈ p'.deco.1.at P.1 ∧ p'.deco.1.f P (x z) = p.deco.1.f P z) ↔ Good P.1 ia ib (mid g g' x) := by sorry
