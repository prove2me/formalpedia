-- Prove2me | solution 1 for GlobalTheory.Transport.LevelDatum.hasRes_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:20:54.693934+00:00
-- url     : https://prove2.me/submissions/12dfb606-301d-40bd-b982-a863bcc3e289

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_c1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubLtOfHasRes
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_fa.hex_d9.Thm_GlobalTheory_Mem_Col2_Splice_adAt_pullV_osmul
import Theorems.hex_34.hex_f1.Thm_GlobalTheory_Mem_Col2_Splice_hasRes_of_mul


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
namespace GlobalTheory.Transport.LevelDatum
theorem _root_.solution {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))} {g : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q}
    (hg : IsPtOf hc g p) (P : ST) {z : Sp E n} (hz : z ∈ p.deco.1.at P.1) {i : Fin n} (hi : i.1 + 1 = n) :
    HasRes P.1 (adAt F P.1 (Col2.pullV g z i)) (p.deco.1.f P z) := by
  obtain ⟨s, hs, hsz⟩ := (mem_locP P.1 _ z).1 hz
  have h := hg.f P _ hsz i hi
  rw [Splice.adAt_pullV_osmul, p.deco.2.f_smul P s z hz] at h
  exact Splice.hasRes_of_mul hs h
end GlobalTheory.Transport.LevelDatum
