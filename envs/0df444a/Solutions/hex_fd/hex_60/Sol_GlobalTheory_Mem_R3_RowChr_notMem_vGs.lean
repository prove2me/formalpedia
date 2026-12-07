-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowChr.notMem_vGs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:53.743835+00:00
-- url     : https://prove2.me/submissions/b429c699-7c3f-468d-becf-a12de0f6a69a

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_4d.hex_11.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IdTransSM
import Definitions.hex_eb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacter
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowChr
namespace GlobalTheory.Mem.R3.RowChr
theorem _root_.solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι)
    (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)), I.Ok → LevOf X I U L →
    ∀ (t : TupU I U) (P : Pl X.B.fields.E), P ∈ L.Q t → P ∉ (X.B.primes px).vGs := by
  intro X px I U L hI hL t P hP hw
  obtain ⟨k, hk⟩ := (hL.is.Pg P).1 (hL.Pg ▸ hw)
  obtain ⟨⟨p, hp, hc, -, hne⟩, -⟩ := hL.is.Q_pl t P hP
  have h1 : ((X.toD7.host.g k : ℕ) : 𝓞 X.B.fields.E) ∈ P.asIdeal := by
    have h0 := L.C.P.pb_over k
    rw [← show _ = L.C.P.pb k from hk] at h0
    have h2 := Ideal.mem_comap.1 h0
    rwa [map_natCast] at h2
  have h2 : ((p : ℕ) : 𝓞 X.B.fields.E) ∈ P.asIdeal := by
    have h0 := Ideal.absNorm_mem P.asIdeal
    rwa [show Ideal.absNorm P.asIdeal = p from hc] at h0
  have h3 : IsCoprime ((p : ℕ) : 𝓞 X.B.fields.E) ((X.toD7.host.g k : ℕ) : 𝓞 X.B.fields.E) :=
    Nat.Coprime.cast ((Nat.coprime_primes hp (X.toD7.host.g_prime k)).2 (hne k))
  obtain ⟨a, b, hab⟩ := h3
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)))
end GlobalTheory.Mem.R3.RowChr
