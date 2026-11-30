-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.resChar_le_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:28:07.007521+00:00
-- url     : https://prove2.me/submissions/4ede5bd0-7bfc-4450-9bbc-7d77c62d68f3

import Mathlib
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Theorems.hex_7a.hex_97.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_exists_absNorm_eq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.IdealNormInequalities
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.HermitianLattices.Ext.L3.IdealNormInequalities
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P.IsMaximal) :
    resChar P ≤ Ideal.absNorm P := by

  obtain ⟨k, hk, hk2⟩ := exists_absNorm_eq_pow hP
  rw [hk2]
  exact Nat.le_self_pow (by omega) _
end Formalism.HermitianLattices.Ext.L3.IdealNormInequalities
