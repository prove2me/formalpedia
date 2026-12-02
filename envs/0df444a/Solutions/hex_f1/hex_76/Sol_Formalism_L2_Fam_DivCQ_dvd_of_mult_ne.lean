-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.dvd_of_mult_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:41.504977+00:00
-- url     : https://prove2.me/submissions/2f1b0df2-5ec3-4401-9bf5-ab1aded03221

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution {P : HeightOneSpectrum (𝓞 D.host.E)} {I : Ideal (𝓞 D.host.E)} (h : mult P I ≠ 0) : P.asIdeal ∣ I :=
  UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.1 h)
end Formalism.L2.Fam.DivCQ
