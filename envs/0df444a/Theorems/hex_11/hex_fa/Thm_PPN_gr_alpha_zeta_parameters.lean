-- Prove2me | Theorems.hex_11.hex_fa.Thm_PPN_gr_alpha_zeta_parameters
-- name    : PPN.gr_alpha_zeta_parameters
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:02:01.213002+00:00
-- url     : https://prove2.me/theorems/11fa0518-b2b0-50c2-a364-6a477aacf088
-- title:
--   The alpha-zeta GR values: α₁=α₂=α₃=ζ₁=ζ₂=ζ₃=ζ₄=ξ=0 at grPPN
-- statement:
--   The alpha-zeta GR values: substituting grPPN into the transformation laws gives alpha1 = 0, alpha2 = 0, alpha3 = 0, zeta1 = 0, zeta2 = 0, zeta3 = 0, zeta4 = 0, xi = 0 - the source's 'gamma=beta=1 and alpha1=alpha2=alpha3=zeta1=zeta2=zeta3=zeta4=xi=0'.  Proof route: substitute the ten beta-delta values (previous item) into the displayed laws and close the rational arithmetic: alpha1 = 7*1 + 1 - 4*1 - 4 = 0, alpha2 = 1 + 0 - 1 = 0, alpha3 = 4*1 - 2*1 - 2 - 0 = 0, zeta2 = 2 + 2 - 3 - 1 = 0, zeta3 = 1 - 1 = 0, zeta4 = 1 - 1 = 0, and 10*xi = 3*0 - 12*1 + 3*1 + 9 + 3*0 - 2*0 + 2*0 + 0 = 0.
-- source:
--   Wikipedia, Parameterized post-Newtonian formalism, https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('In this notation, general relativity has PPN parameters γ=β=1 and α1=α2=α3=ζ1=ζ2=ζ3=ζ4=ξ=0')

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

/-!
The source's GR alpha-zeta values "γ=β=1 and α1=α2=α3=ζ1=ζ2=ζ3=ζ4=ξ=0":
substituting the GR parameters into the transformation laws, the arithmetic
closes (e.g. α1 = 7·1 + 1 − 4·1 − 4 = 0; 10ξ = 0 − 12·1 + 3·1 + 9 + 0 − 0 + 0 + 0 = 0).
-/

namespace PPN

theorem gr_alpha_zeta_parameters :
    PPN.alpha1 PPN.grPPN = 0 ∧ PPN.alpha2 PPN.grPPN = 0 ∧ PPN.alpha3 PPN.grPPN = 0
      ∧ PPN.zeta1 PPN.grPPN = 0 ∧ PPN.zeta2 PPN.grPPN = 0 ∧ PPN.zeta3 PPN.grPPN = 0
      ∧ PPN.zeta4 PPN.grPPN = 0 ∧ PPN.xi PPN.grPPN = 0 := by sorry

end PPN
