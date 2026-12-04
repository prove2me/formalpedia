-- Prove2me | solution 1 for Formalism.L2.Col.stab_pair_dvd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:56.651482+00:00
-- url     : https://prove2.me/submissions/df40280e-34d9-43e6-9935-2fe8a99edae9

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_48.hex_cb.Thm_Formalism_L2_Col_stab_pair_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} (Y : Cpl S) {D : ℕ}
    (h : ∀ d : S.D, Nat.card (MulAction.stabilizer S.G d) ∣ D) (p : Y.Pts) : Nat.card (MulAction.stabilizer S.G p) ∣ D := (stab_pair_dvd Y p).trans (h p.1.1)
end Formalism.L2.Col
