-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:45.859173+00:00
-- url     : https://prove2.me/submissions/f635bdbf-4d7e-4a82-90c2-a68e46773a12

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 17).pLower = 7 / 10 := rfl
end Besicovitch
