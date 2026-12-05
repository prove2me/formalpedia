-- Prove2me | solution 1 for GlobalTheory.KerT.below_finite_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:35.446793+00:00
-- url     : https://prove2.me/submissions/c8a3b76f-31e3-4e81-8219-368165c63c84

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Theorems.hex_71.hex_a1.Thm_GlobalTheory_KerT_below_eq_dnSet
import Theorems.hex_3a.hex_70.Thm_Formalism_L2_Col_DecoSet_dnSet_finite
import Theorems.hex_89.hex_de.Thm_Formalism_L2_Col_DecoSet_dnSet_nonempty
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox JetsIn moveScal)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (A : Amb X) (u : Pr.Word) (i j : ℕ)
variable {Pr : Primes X} {u : Pr.Word} {SG : Finset (HeightOneSpectrum (𝓞 X.E))} {n : ℕ}
namespace GlobalTheory.KerT
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) {P : Pr.vT u} (hP : MoveHyp (Pr.vT u) SG P)
    (d : DecoSet X.E n (Pr.vT u) SG) :
    {d₀ : DecoSet X.E n (Pr.vT u) SG | d₀.1.IsUp P (Pr.T u : 𝓞 X.E) d.1}.Finite ∧
      {d₀ : DecoSet X.E n (Pr.vT u) SG | d₀.1.IsUp P (Pr.T u : 𝓞 X.E) d.1}.Nonempty := by
  rw [below_eq_dnSet hX hPr hP]
  exact ⟨d.dnSet_finite P hP.ne _, d.dnSet_nonempty P hP (T_unif hX hPr u P).1 (T_unif hX hPr u P).2⟩
end GlobalTheory.KerT
