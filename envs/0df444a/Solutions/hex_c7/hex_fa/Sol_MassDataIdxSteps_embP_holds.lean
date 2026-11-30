-- Prove2me | solution 1 for MassDataIdxSteps.embP_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:16:03.899852+00:00
-- url     : https://prove2.me/submissions/06e853ce-3c10-4020-b645-9186c6793b23

import Mathlib
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_66.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GenOfTwo
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Theorems.hex_64.hex_8d.Thm_MassDataIdxEmb_two_primes
import Theorems.hex_d4.hex_b0.Thm_MassDataIdxEmb_emb_of_two
import Theorems.hex_94.hex_3d.Thm_MassDataIdxRes_split_transport
import Theorems.hex_07.hex_57.Thm_MassDataIdxSteps_gOf_prime
import Theorems.hex_3b.hex_5f.Thm_MassDataIdxSteps_resArith_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open NumberField Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
namespace MassDataIdxSteps
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (p : TypX X) : EmbP X p := by
  have hgp : Fact (gOf p).Prime := ⟨gOf_prime X p⟩
  have hmem : ((gOf p : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal := (resArith_holds X p).2.1
  have hsplit : {w : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.E) |
      ((gOf p : ℕ) : 𝓞 X.B.I.E) ∈ w.asIdeal}.ncard = Module.finrank ℚ X.B.I.E := by
    unfold gOf
    split_ifs
    · exact MassDataIdxRes.split_transport X.ιE _ (D.nd.g_split 0)
    · exact MassDataIdxRes.split_transport X.ιE _ (D.nd.g_split 1)
  obtain ⟨Q, Q', hQ, hQ', hne, hQo, hQ'o⟩ :=
    MassDataIdxEmb.two_primes (F := X.B.I.F) (E := X.B.I.E) X.B.I.cm.deg2 (gOf p) hsplit p.1 hmem
  exact MassDataIdxEmb.emb_of_two X.B.I.cm.deg2 p.1 Q Q' hne
end MassDataIdxSteps
